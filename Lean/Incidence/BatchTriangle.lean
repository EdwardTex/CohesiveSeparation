import Std

namespace BatchTriangle

variable {R : Type} (x d : R → Int)
def y (r : R) := x r + d r
def z (r : R) := x r + 2*d r

-- Each projected pair labels at most one input row.
theorem unique (inj : ∀ r s, x r = x s → d r = d s → r = s)
    (r s : R) (h :
      (x r = x s ∧ y x d r = y x d s) ∨
      (y x d r = y x d s ∧ z x d r = z x d s) ∨
      (x r = x s ∧ z x d r = z x d s)) : r = s := by
  unfold y z at h
  apply inj <;> omega

-- A triangle made from edges xy(r), yz(s), xz(t) is monochromatic.
theorem diagonal (inj : ∀ r s, x r = x s → d r = d s → r = s)
    (ap : ∀ r s t, d r + d s = 2*d t → d r = d t)
    (r s t : R) (a : x r = x t) (b : y x d r = y x d s)
    (c : z x d s = z x d t) : r = t ∧ s = t := by
  unfold y at b
  unfold z at c
  have same := ap r s t (by omega)
  constructor <;> apply inj <;> omega

end BatchTriangle
