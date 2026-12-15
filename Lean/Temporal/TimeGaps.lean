import SpanDelta

/- Sliding windows are half-open [s,s+w). A single pair contributes
   zero or one contact per timestamp. -/
namespace TimeGaps
open SpanDelta
abbrev Data := Nat → Bool
def total (p : Data) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (p s).toNat + total p (s+1) n

theorem split (p : Data) (s n m : Nat) :
    total p s (n+m) = total p s n + total p (s+n) m := by
  induction n generalizing s with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_add,total,total,ih,show s+1+n = s+(n+1) by omega,Nat.add_assoc]

theorem cap (p : Data) (s n : Nat) : total p s n ≤ n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total]
    have := ih (s+1)
    cases p s <;> simp <;> omega

theorem move (p : Data) (w a b : Nat) (h : a ≤ b) :
    total p a w + total p (a+w) (b-a) = total p a (b-a) + total p b w := by
  rw [←split,Nat.add_comm w,split,Nat.add_sub_of_le h]

def insert (p : Data) (t i : Nat) := if i = t then true else p i
theorem edit (p : Data) (t : Nat) (m : p t = false) (s w : Nat) :
    total (insert p t) s w =
    total p s w + if s ≤ t ∧ t < s+w then 1 else 0 := by
  induction w generalizing s with
  | zero => simp [total]; split <;> omega
  | succ w ih =>
    rw [total,total,ih]
    by_cases e : s = t
    · subst s; simp [insert,m]; split <;> omega
    · rw [insert,if_neg e]
      split <;> split <;> omega

def gap (p : Data) (w g t : Nat) : Span :=
  fun s => s ≤ t ∧ t < s+w ∧ total p s w + 1 = g

theorem turned (p : Data) (w g t s : Nat) (m : p t = false) :
    (total (insert p t) s w ≥ g ∧ total p s w < g) ↔ gap p w g t s := by
  rw [edit p t m]
  unfold gap
  split <;> omega

/- An interval inside a new active run. Between any two distinct changed
   runs there is an unchanged active window. -/
inductive Zig (p : Data) (w g : Nat) : Nat → Nat → Nat → Prop
  | last (s) (lo : total p s w + 1 = g) : Zig p w g s s 0
  | more {a b c z n} (l : a < b) (r : b < c) (lo : total p a w + 1 = g)
      (hi : g ≤ total p b w) (tail : Zig p w g c z n) : Zig p w g a z (n+1)

variable {p : Data} {w g t a z n : Nat}
theorem first (h : Zig p w g a z n) : a ≤ z ∧ total p a w + 1 = g := by
  induction h with
  | last s lo => exact ⟨Nat.le_refl _,lo⟩
  | more l r lo _ _ ih => exact ⟨by omega,lo⟩

theorem spend (h : Zig p w g a z n) :
    n ≤ total p a (z-a) ∧ total p a (z-a) + n ≤ z-a := by
  induction h with
  | last => simp [total]
  | @more a b c z n l r lo hi tail ih =>
    obtain ⟨k,s⟩ := first tail
    have u := move p w a b (by omega)
    have v := move p w b c (by omega)
    have d := cap p (a+w) (b-a)
    have e := cap p b (c-b)
    have e1 := split p a (b-a) (z-b)
    have e2 := split p b (c-b) (z-c)
    rw [Nat.add_sub_of_le (by omega : a ≤ b),show b-a+(z-b) = z-a by omega] at e1
    rw [Nat.add_sub_of_le (by omega : b ≤ c),show c-b+(z-c) = z-b by omega] at e2
    omega

theorem bound (h : Zig p w g a z n) (l : z ≤ t) (r : t < a+w)
    (m : p t = false) : n+1 ≤ min g (w-g+1) := by
  obtain ⟨f,q⟩ := first h
  have b := spend h
  have y := cap p z (t-z)
  have v := cap p (t+1) (a+w-(t+1))
  have e1 := split p a (z-a) (a+w-z)
  rw [Nat.add_sub_of_le f,show z-a+(a+w-z) = w by omega] at e1
  have e2 := split p z (t-z) ((a+w-(t+1))+1)
  rw [Nat.add_sub_of_le l,show t-z+(a+w-(t+1)+1) = a+w-z by omega,total,m,
    Bool.toNat_false] at e2
  omega

/- A maximal remaining interval cannot be followed by a point outside
   it, still inside J, without crossing a changed start. -/
theorem between {I J G : Span} {b c : Nat} (j : interval J)
    (r : tall (fun s => J s ∧ ¬ G s) I)
    (u : I b) (v : J c ∧ ¬ G c) (o : b < c) (out : ¬ I c) :
    ∃ x, b < x ∧ x < c ∧ G x := by
  apply Classical.byContradiction
  intro no
  let K : Span := fun s => b ≤ s ∧ s ≤ c
  have hb : K b := ⟨Nat.le_refl _, Nat.le_of_lt o⟩
  have i : interval K := by
    refine ⟨⟨b,hb⟩,?_⟩
    intro x y l h s a d
    exact ⟨Nat.le_trans l.1 a, Nat.le_trans d h.2⟩
  have m := merge r.1 i ⟨b,u,hb⟩
  apply out
  apply r.2.2 _ m _ (fun _ h => .inl h) c (.inr ⟨Nat.le_of_lt o,Nat.le_refl _⟩)
  rintro s (h|⟨l,e⟩)
  · exact r.2.1 s h
  refine ⟨j.2 b c (r.2.1 b u).1 v.1 s l e,fun g => ?_⟩
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact (r.2.1 _ u).2 g
  rcases Nat.eq_or_lt_of_le e with rfl|e
  · exact v.2 g
  exact no ⟨s,l,e,g⟩

private theorem chain {J : Span} (j : interval J) (m : p t = false)
    (live : ∀ s, J s → g ≤ total (insert p t) s w) (n : Nat)
    (I : Nat → Span) (b : Nat → Nat)
    (ok : ∀ i, i ≤ n+1 → tall (fun s => J s ∧ ¬gap p w g t s) (I i) ∧ I i (b i))
    (ord : ∀ i, i ≤ n → b i < b (i+1) ∧ ¬I i (b (i+1))) :
    ∃ a z, b 0 < a ∧ gap p w g t a ∧ gap p w g t z ∧ Zig p w g a z n := by
  have r := ok 0 (by omega)
  have s := ok 1 (by omega)
  have h := s.1.2.1 _ s.2
  have o := ord 0 (by omega)
  obtain ⟨x,l,d,q⟩ := between j r.1 r.2 h o.1 o.2
  induction n generalizing I b x with
  | zero => exact ⟨x,x,l,q,q,.last x q.2.2⟩
  | succ n ih =>
    have u := ok 2 (by omega)
    have v := u.1.2.1 _ u.2
    have e := ord 1 (by omega)
    obtain ⟨y,f,k,z⟩ := between j s.1 s.2 v e.1 e.2
    have high : g ≤ total p (b 1) w := by
      apply Nat.le_of_not_lt
      intro low
      exact h.2 ((turned p w g t _ m).mp ⟨live _ h.1,low⟩)
    obtain ⟨a,c,lt,_,last,tail⟩ := ih (fun i => I (i+1)) (fun i => b (i+1))
      (fun i a => ok (i+1) (by omega)) (fun i a => ord (i+1) (by omega)) s u v e y f k z
    exact ⟨x,c,l,q,last,.more d lt q.2.2 high tail⟩

/- For n+1 ordered temporal children of one birth, use one representative
   per child. Consecutive representatives must belong to different runs. -/
theorem children {J : Span} (j : interval J) (m : p t = false)
    (live : ∀ s, J s → g ≤ total (insert p t) s w) (n : Nat)
    (I : Nat → Span) (b : Nat → Nat)
    (ok : ∀ i, i ≤ n → tall (fun s => J s ∧ ¬gap p w g t s) (I i) ∧ I i (b i))
    (ord : ∀ i, i < n → b i < b (i+1) ∧ ¬I i (b (i+1))) :
    (n+1) + 2 ≤ min g (w-g+1) + 3 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,z,_,u,v,h⟩ := chain j m live n I b ok (fun i a => ord i (by omega))
    have := bound h v.1 u.2.1 m
    omega

end TimeGaps
