import TraceUnion

namespace ProbePalette
open TraceUnion Cone
variable {V : Type} {B G D : Host V} {W : Edge V} {k a : Nat}

def atLevel (B : Host V) (a : Nat) (v : V) :=
  ∃ W, good B a W ∧ W v

def entire (B : Host V) (a : Nat) (W : Edge V) :=
  ∀ v, W v → atLevel B a v

theorem zero (B : Host V) (W : Edge V) : entire B 0 W := by
  intro v m
  refine ⟨W,?_,m⟩
  intro x _
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem bottom (g : gains B G k W) :
    ∃ a, a < k ∧ entire B a W ∧ ¬entire B (a+1) W := by
  have n : ¬entire B k W := by
    obtain ⟨_,v,h,t⟩ := g
    exact fun e => t (e v h)
  clear g
  induction k with
  | zero => exact (n (zero B W)).elim
  | succ k ih =>
    by_cases e : entire B k W
    · exact ⟨k,by omega,e,n⟩
    obtain ⟨i,h,b,s⟩ := ih e
    exact ⟨i,by omega,b,s⟩

-- Skip an entire list of possible new witnesses without assuming it is nodup.
theorem skipList {E : Type} (xs : List E) {P Q : E → Prop} (m : Many k P)
    (l : a + xs.length ≤ k) (h : ∀ e, P e → Q e ∨ e ∈ xs) : Many a Q := by
  induction xs generalizing k P with
  | nil =>
    apply BlockTools.mono _ (BlockTools.weaken (show a ≤ k by simpa using l) m)
    exact fun e u => (h e u).resolve_right (by simp)
  | cons x xs ih =>
    simp only [List.length_cons] at l
    cases k with
    | zero => omega
    | succ k =>
      apply ih (StarBarrier.skipOne m x) (by omega)
      intro e u
      exact (h e u.1).imp_right (fun s => (List.mem_cons.mp s).resolve_left u.2)

def copies (c : Edge V → Nat) (xs : List (Edge V)) (a : Nat) :=
  xs.filter fun e => c e == a

def slots (c : Edge V → Nat) : List (Edge V) → List Nat
  | [] => []
  | e::es => (c e + (copies c es (c e)).length + 1) :: slots c es

theorem length (c : Edge V → Nat) (xs : List (Edge V)) :
    (slots c xs).length = xs.length := by
  induction xs <;> simp_all [slots]

theorem window (c : Edge V → Nat) (xs : List (Edge V)) (lo : a < k)
    (hi : k ≤ a + (copies c xs a).length) : k ∈ slots c xs := by
  induction xs with
  | nil => simp [copies] at hi; omega
  | cons x xs ih =>
    rw [slots,List.mem_cons]
    by_cases e : c x = a
    · have eq : copies c (x::xs) a = x :: copies c xs a := by simp [copies,e]
      rw [eq,List.length_cons] at hi
      rw [e]
      by_cases d : k ≤ a + (copies c xs a).length
      · exact Or.inr (ih d)
      · exact Or.inl (by omega)
    · have eq : copies c (x::xs) a = copies c xs a := by simp [copies,e]
      rw [eq] at hi
      exact Or.inr (ih hi)

-- Removing any packet from a minimal positive batch leaves every old layer unchanged.
theorem pin (c : Edge V → Nat) (xs : List (Edge V))
    (color : ∀ e ∈ xs, ∀ i, entire B i e ↔ i ≤ c e)
    (delta : ∀ e, G e → D e ∨ e ∈ xs)
    (base : ∀ e, B e → D e) (off : quiet B D) (on : gains B G k W) :
    k ∈ slots c xs := by
  obtain ⟨j,lo,all,gap⟩ := bottom on
  apply window c xs lo
  apply Classical.byContradiction
  intro bad
  let U := joins W (atLevel B (j+1))
  have ok : good D (j+1) U := by
    intro x m
    by_cases t : atLevel B (j+1) x
    · obtain ⟨T,r,h⟩ := t
      apply BlockTools.mono _ (r _ h)
      rintro e ⟨u,v,w⟩
      exact ⟨base e u,v,fun y p => Or.inr ⟨T,r,w _ p⟩⟩
    · apply skipList (copies c xs j) (on.1 _ (m.resolve_right t)) (by omega)
      rintro e ⟨u,v,w⟩
      rcases delta _ u with d|l
      · exact Or.inl ⟨d,v,fun y p => Or.inl (w _ p)⟩
      have b := (color e l j).mp (fun y p => all _ (w _ p))
      have n : ¬j+1 ≤ c e := fun r => t ((color e l (j+1)).mpr r x v)
      exact Or.inr (List.mem_filter.mpr ⟨l,beq_iff_eq.mpr (by omega)⟩)
  apply gap
  intro x t
  exact Classical.byContradiction (fun n => off (j+1) U ⟨ok,x,Or.inl t,n⟩)

end ProbePalette
