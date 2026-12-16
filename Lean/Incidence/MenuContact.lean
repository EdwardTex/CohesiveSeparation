import ContactGeometry

namespace MenuContact
open HyperTriangle UniformSeal DeltaFamily
variable {V : Type} {D A B E : SetOf V} {x y : V}

noncomputable def via (A B : SetOf V) (xs : List (SetOf V)) : Nat := by
  classical
  exact (xs.filter (fun e => decide (tri A B e))).length

noncomputable def count (x y : V) (xs : List (SetOf V)) : Nat := by
  classical
  exact (xs.filter (fun e => decide (e x ∧ e y))).length

theorem companions (a : arm D A x) (b : arm D B y) (ne : x ≠ y) (met : meet A B)
    (xs : List (SetOf V)) (inside : ∀ e ∈ xs, sub e D) :
    via A B xs = count x y xs := by
  classical
  induction xs with
  | nil => simp [via,count]
  | cons e xs ih =>
    have step := ih (fun f h => inside f (by simp [h]))
    have same := booster a b ne met (inside e (by simp))
    unfold via count at *
    simp only [List.filter_cons, same]
    split <;> simp [step]

theorem offset (a : arm D A x) (b : arm D B y) (ne : x ≠ y) (met : meet A B)
    (xs : List (SetOf V)) (inside : ∀ e ∈ xs, sub e D)
    (e : sub E D) (ex : E x) (ey : E y) (on : Bool) (pad other k j : Nat)
    (l : count x y xs ≤ j) (p : pad = j - count x y xs) :
    (k ≤ via A B (if on then E :: xs else xs) + pad + other ↔
      k ≤ j + on.toNat + other) := by
  have base := companions a b ne met xs inside
  have add : via A B (E :: xs) = via A B xs + 1 := by
    classical
    have h := (booster a b ne met e).mpr ⟨ex,ey⟩
    simp [via,h]
  cases on <;> simp <;> omega

-- Old faces alone cannot mediate a second, unintended link.
theorem noCross (a : arm D A x) (b : arm D B y) (e : sub E D)
    (n : ¬meet A B ∨ x = y ∨ ¬E x ∨ ¬E y) : ¬tri A B E := by
  rw [ContactGeometry.mixedIff a b e]
  grind

end MenuContact
