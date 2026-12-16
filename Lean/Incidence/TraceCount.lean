import TraceCell
namespace TraceCount
open Cone TraceUnion TraceCell
variable {V : Type} {d : Nat} {E : Fin (d+1) → Edge V} {root : Edge V}

def trace (x : Fin (2^d)) (i : Fin (d+1)) :=
  i.val = 0 ∨ x.val.testBit (i.val - 1) = true

theorem distinguish (x y : Fin (2^d)) (h : ∀ i, trace x i ↔ trace y i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases t : n < d
  · have eq := h ⟨n+1, by omega⟩
    simp [trace] at eq
    exact eq
  · have le : 2^d ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt le)]

theorem count (h : ∀ J : Fin (d+1) → Prop, J 0 →
    ∃ v, ¬root v ∧ ∀ i, E i v ↔ J i) :
    Many (2^d) (fun v => E 0 v ∧ ¬root v) := by
  have ex (x : Fin (2^d)) := h (trace x) (Or.inl rfl)
  let f := fun x => Classical.choose (ex x)
  have p (x) : ¬root (f x) ∧ ∀ i, E i (f x) ↔ trace x i := Classical.choose_spec (ex x)
  refine ⟨f,fun x => ⟨((p x).2 _).mpr (Or.inl rfl),(p x).1⟩,?_⟩
  intro x y e
  apply distinguish
  intro i
  rw [←(p x).2 i,←(p y).2 i,e]

-- Contexts may select a different host and threshold for each test.
theorem bound (xs : List V) (free : ∀ v, E 0 v ∧ ¬root v → v ∈ xs)
    (ctx : ∀ J : Fin (d+1) → Prop, J 0 →
      ∃ (B D : Host V) (G : Fin (d+1) → Host V) (S : Fin (d+1) → Edge V) (k : Nat),
        (∀ i, J i → gains B (G i) k (S i)) ∧ quiet B D ∧
        (∀ i, J i → loss (G i) D (E i)) ∧
        (∀ i, J i → ∀ j, sub (E j) (S i)) ∧
        (∀ j, ¬J j → D (E j) ∧ ∀ i, J i → ¬G i (E j)) ∧
        (∀ v, root v → (∀ i, J i → E i v) →
          ∃ i, J i ∧ ∃ a, inc D (together J S) v a ∧ ¬G i a)) : 2^d ≤ xs.length := by
  apply BlockTools.bound _ free
  apply count
  intro J j
  obtain ⟨B,D,G,S,k,p,n,l,c,o,r⟩ := ctx J j
  exact pattern p n ⟨0,j⟩ l c o r

theorem budget {m a b cost : Nat} (bill : a + 2*(m-a) ≤ cost)
    (cap : a ≤ b) : 2*m-b ≤ cost := by omega

end TraceCount
