import ContactScale

namespace ContactPacking

-- s points of one colour, grouped in batches of r; t counts
-- full batches, with at most one unfinished batch.
theorem pack {s r t p d : Nat} (size : t*r ≤ s) (hi : r^p ≤ d) :
    (t+1)*r^(p+1) ≤ s*d + r^(p+1) := by
  rw [Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add_right
  rw [Nat.pow_succ, Nat.mul_comm (r^p), ← Nat.mul_assoc]
  exact Nat.mul_le_mul size hi

-- Rounding the (p-1)-st root of the demand up costs at most
-- a factor 2^(p-1) in degree.
theorem round {r d p : Nat} (pos : 0 < d) (lo : (r-1)^p ≤ d) :
    r^p ≤ 2^p*d := by
  by_cases h : r ≤ 1
  · have u := Nat.pow_le_pow_left (Nat.le_trans h (by decide : 1 ≤ 2)) p
    exact Nat.le_trans u (Nat.le_mul_of_pos_right _ pos)
  have u := Nat.pow_le_pow_left (by omega : r ≤ 2*(r-1)) p
  rw [Nat.mul_pow] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left _ lo)

-- The valid levels of a shared root after padding by a regular
-- block follow from a local floor and peeling outside points first.
theorem level {X : Type} (deg : (X → Prop) → X → Nat)
    (x : X) (d k : Nat)
    (block : X → Prop) (here : block x)
    (floorBound : ∀ y, block y → d ≤ deg block y)
    (external : X → Prop)
    (low : ∀ S y, external y → deg S y ≤ d)
    (base : ∀ S : X → Prop, (∀ y, S y → ¬external y) → deg S x ≤ d) :
    (∃ S : X → Prop, S x ∧ ∀ y, S y → k ≤ deg S y) ↔ k ≤ d := by
  constructor
  · rintro ⟨S,h,v⟩
    by_cases small : k ≤ d
    · exact small
    have out : ∀ y, S y → ¬external y :=
      fun y hy e => small (Nat.le_trans (v y hy) (low _ y e))
    exact Nat.le_trans (v _ h) (base _ out)
  intro t
  exact ⟨block,here,fun y hy => Nat.le_trans t (floorBound _ hy)⟩

end ContactPacking
