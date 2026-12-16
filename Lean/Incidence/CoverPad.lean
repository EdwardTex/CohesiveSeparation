import Std

namespace CoverPad

-- A role is a set of recipes. D restricts the usable recipes, for
-- example to the complement of a class of the old substitute.
variable {I X : Type} {R : I → X → Prop} {D : X → Prop}

def subOn (R : I → X → Prop) (D : X → Prop) (i j : I) :=
  ∀ x, D x → R i x → R j x

def minimal (R : I → X → Prop) (D : X → Prop) (i : I) :=
  ∀ j, subOn R D j i → subOn R D i j

-- If a prescription is not a copy of the reserved one, use a pad
-- outside the reserved set. This is valid even for overlapping roles.
theorem split {i : I} (h : minimal R D i) (j : I) :
    subOn R D i j ∧ subOn R D j i ∨ ∃ x, D x ∧ R j x ∧ ¬R i x := by
  by_cases q : subOn R D j i
  · exact .inl ⟨h j q,q⟩
  right
  apply Classical.byContradiction
  intro n
  exact q fun x d p => Classical.byContradiction fun f => n ⟨x,d,p,f⟩

theorem pad {i : I} (h : minimal R D i) {y : X} (d : D y) (p : R i y) :
    ∀ j, R j y ∨ ∃ x, D x ∧ R j x ∧ ¬R i x := by
  intro j
  exact (split h j).imp (fun m => m.1 y d p) id

-- Exactly one continuation is necessary at the switched middle.
-- No input available to the substitute belongs to its missing class.
theorem middle {i : I} (h : minimal R D i)
    {v y : X} (nv : ¬R i v) (dy : D y) (p : R i y)
    (go : Prop) :
    (∀ j, R j v ∨ (∃ x, D x ∧ R j x ∧ ¬R i x) ∨ (go ∧ R j y)) ↔ go := by
  constructor
  · intro live
    rcases live i with impossible | ⟨x,_,a,b⟩ | ok
    · exact (nv impossible).elim
    · exact (b a).elim
    · exact ok.1
  · intro ok j
    rcases pad h dy p j with a|b
    · exact .inr (.inr ⟨ok,a⟩)
    exact .inr (.inl b)

theorem inert {i : I} {v y : X} (dv : D v) (dy : D y) :
    ¬ ∃ x, (x = v ∨ (D x ∧ ¬R i x) ∨ x = y) ∧ ¬ D x := by
  rintro ⟨x,(rfl|⟨a,_⟩|rfl),n⟩
  · exact n dv
  · exact n a
  · exact n dy

-- Among identical recipe sets with fresh keys the largest quota binds.
theorem reserve (k : I → Nat) {i : I} (h : ∀ j, k j ≤ k i)
    {r : Nat} (le : r ≤ k i) (n : Nat) :
    (∀ j, k j ≤ k i - r + n) ↔ r ≤ n := by
  constructor
  · intro z
    have := z i
    omega
  · intro z j
    have := h j
    omega

end CoverPad
