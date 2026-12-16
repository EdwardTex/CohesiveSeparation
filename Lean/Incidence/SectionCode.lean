import Std

namespace SectionCode

-- Multilinear coefficients in binary subset order. Substituting x
-- combines each consecutive pair into one new coefficient.
abbrev Row := Nat → Nat
def step (x : Nat) (a : Row) : Row := fun i => a (2*i) + x*a (2*i+1)
def diff (n : Nat) (a b : Row) := ∃ i < 2^n, a i ≠ b i

theorem affine {a b c d x y : Nat} (lt : x < y)
    (e : a+x*b = c+x*d) (f : a+y*b = c+y*d) : a = c ∧ b = d := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc x z 1,Nat.add_mul,Nat.add_mul x (z+1) d] at f
  have e2 : (z+1)*b = (z+1)*d := by omega
  have h : b = d := Nat.mul_left_cancel (Nat.succ_pos z) e2
  subst d
  exact ⟨by omega,rfl⟩

theorem unique {n x y : Nat} {a b : Row}
    (g : diff (n+1) a b) (h : ¬diff n (step x a) (step x b))
    (k : ¬diff n (step y a) (step y b)) : x = y := by
  obtain ⟨i,l,e⟩ := g
  rw [Nat.pow_succ] at l
  have u : i/2 < 2^n := by omega
  have eq : step x a (i/2) = step x b (i/2) :=
    Classical.byContradiction fun p => h ⟨_,u,p⟩
  have eq' : step y a (i/2) = step y b (i/2) :=
    Classical.byContradiction fun p => k ⟨_,u,p⟩
  unfold step at eq eq'
  have both : x ≠ y → a (2*(i/2)) = b (2*(i/2)) ∧ a (2*(i/2)+1) = b (2*(i/2)+1) :=
    fun ne => if t : x < y then affine t eq eq' else affine (by omega) eq' eq
  apply Classical.byContradiction
  intro ne
  rcases both ne with ⟨s,t⟩
  have cases : 2*(i/2) = i ∨ 2*(i/2)+1 = i := by omega
  exact e (cases.elim (fun p => by rwa [p] at s) (fun p => by rwa [p] at t))

-- Delete at most one choice per constraint, preserving an increasing list.
theorem choose {A : Type} (L : List A) (ok : A → Nat → Prop)
    (bad : ∀ a ∈ L, ∀ i j, ¬ok a i → ¬ok a j → i = j)
    (f : Nat → Nat) (inc : ∀ i j, i < j → f i < f j) :
    ∃ i ≤ L.length, ∀ a ∈ L, ok a (f i) := by
  induction L generalizing f with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a L ih =>
    have b := bad a (by simp)
    have rest : ∀ y ∈ L, ∀ i j, ¬ok y i → ¬ok y j → i = j :=
      fun y m => bad y (by simp [m])
    by_cases fail : ∃ k, ¬ok a (f k)
    · obtain ⟨k,h⟩ := fail
      let skip := fun i => if i < k then i else i+1
      have s : ∀ i j, i < j → f (skip i) < f (skip j) := by
        intro i j lt
        apply inc
        unfold skip
        split <;> split <;> omega
      obtain ⟨i,m,t⟩ := ih rest (fun i => f (skip i)) s
      refine ⟨skip i,by simp [skip]; split <;> omega,?_⟩
      intro z p
      rcases List.mem_cons.mp p with rfl|w
      · apply Classical.byContradiction
        intro n
        have e := b _ _ h n
        unfold skip at e
        split at e
        · have := inc i k (by omega)
          omega
        · have := inc k (i+1) (by omega)
          omega
      exact t z w
    obtain ⟨i,m,t⟩ := ih rest f inc
    refine ⟨i,by simp; omega,?_⟩
    intro z p
    rcases List.mem_cons.mp p with rfl|w
    · exact Classical.byContradiction fun h => fail ⟨i,h⟩
    exact t z w

def eval (w : List Nat) (a : Row) := (w.foldl (fun row x => step x row) a) 0

theorem separate (n : Nat) (L : List (Row × Row))
    (d : ∀ e ∈ L, diff n e.1 e.2) :
    ∃ w : List Nat, w.length = n ∧ (∀ x ∈ w, x ≤ L.length) ∧
      ∀ e ∈ L, eval w e.1 ≠ eval w e.2 := by
  induction n generalizing L with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    intro e m
    obtain ⟨i,h,g⟩ := d e m
    have : i = 0 := by simp at h; omega
    subst i
    exact g
  | succ n ih =>
    let go := fun (x : Nat) (e : Row × Row) => (step x e.1,step x e.2)
    obtain ⟨x,h,g⟩ := choose L (fun e y => diff n (step y e.1) (step y e.2))
      (fun e m _ _ => unique (d e m)) id (fun _ _ t => t)
    have next : ∀ e ∈ L.map (go x), diff n e.1 e.2 := by
      intro e b
      obtain ⟨z,m,rfl⟩ := List.mem_map.mp b
      exact g z m
    obtain ⟨w,len,bound,t⟩ := ih _ next
    refine ⟨x::w,by simp [len],?_,fun e m => t (go x e) (List.mem_map.mpr ⟨e,m,rfl⟩)⟩
    intro z b
    rcases List.mem_cons.mp b with rfl|s
    · exact h
    simpa using bound z s

end SectionCode
