import Std

namespace BlendPairs

-- Main facets of a simplex are indexed by the one omitted point.
variable {V : Type}
def avoids (x y i : V) := x ≠ i ∧ y ≠ i

def meets (a b c d i : V) (A B back : Prop) :=
  (A ∧ avoids a b i) ∨ (B ∧ avoids c d i) ∨ (back ∧ avoids a c i)

theorem gate (a b c d : V) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (A B back : Prop) :
    (∀ i, meets a b c d i A B back) ↔ A ∧ B := by
  constructor
  · intro h
    have l := h c
    have r := h a
    simp [meets,avoids] at l r
    exact ⟨l.1,r.1⟩
  · rintro ⟨x,y⟩ i
    by_cases f : avoids a b i
    · exact .inl ⟨x,f⟩
    refine .inr (.inl ⟨y,?_⟩)
    constructor
    · exact fun e => f (e ▸ (show avoids a b c from ⟨ac,bc⟩))
    · exact fun e => f (e ▸ (show avoids a b d from ⟨ad,bd⟩))

theorem wire (a b c d : V) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (A B : Prop) :
    (∀ i, (A ∧ avoids a b i) ∨ (B ∧ avoids c d i)) ↔ A ∧ B := by
  simpa [meets] using gate a b c d ac ad bc bd A B False

-- Three facets of a simplex on at least four points have a common point.
theorem common (p : Nat) (h : 3 ≤ p) (a b c : Fin (p+1)) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  apply Classical.byContradiction
  intro bad
  have choose (d : Fin (p+1)) : d = a ∨ d = b ∨ d = c := by
    have k : ¬(d ≠ a ∧ d ≠ b ∧ d ≠ c) := fun s => bad ⟨d,s⟩
    omega
  have := choose ⟨0,by omega⟩
  have h1 := choose ⟨1,by omega⟩
  have h2 := choose ⟨2,by omega⟩
  have h3 := choose ⟨3,by omega⟩
  simp only [Fin.ext_iff] at this h1 h2 h3
  omega

end BlendPairs
