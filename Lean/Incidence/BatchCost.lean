import Std

namespace BatchCost

-- Work left for one unpublished batch, after one slice.
theorem slice (work budget slots : Nat) (h : work ≤ (slots+1)*budget) :
    work - budget ≤ slots*budget := by
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem lag {old cur D : Nat} (a : old ≤ D) (b : cur < D) : old+cur < 2*D := by
  omega

-- (1-beta) * 3 + beta * (gamma-3)/2 < 2*beta, gamma=3957/1000.
theorem triple :
    6 * (2000-1327) * 1000 + 1327 * 957 < 4 * 1327 * 1000 ∧
    1327 * 3 < 2000 * 2 ∧ 3957 < 4000 := by decide

-- With r=5p/8 and a+c=p, suffices that a/c+c/a ≤ 25/12
-- and ac ≤ p²/4. Rank five is checked separately.
theorem balance :
    (72-25) * 25 > 12 * (2 * 5 * 8 + 16) ∧
    (6 * 6 - 4 - 9) * 25^2 > 6 * (2 * 5 * 25 * 8 + 6 * 64) := by decide

theorem strict (p : Nat) (h : 4 ≤ p) :
    5*p*p < (p-1)*(5*p+8) ∧ (p-2)*(5*p+8) ≤ 5*p*p := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 4+q-1 = 3+q from by omega, show 4+q-2 = 2+q from by omega]
  simp only [Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_comm q (5*q)]
  omega

end BatchCost
