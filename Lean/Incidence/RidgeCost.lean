import Std

namespace RidgeCost

-- T = ceiling square root of N. Initial ridges of degree >= T
-- are materialized offline. An online promotion needs T new entries.
theorem heavy {n p t count : Nat} (pos : 0 < t) (cap : n ≤ t*t)
    (mass : count*t ≤ p*n) : count ≤ p*t := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  exact Nat.le_trans mass (Nat.mul_le_mul_left p cap)

theorem rebuild {p t moves raised scans : Nat}
    (debt : raised*t ≤ p*moves)
    (cost : scans ≤ raised*(p*t)*(2*t)) :
    scans ≤ p*moves*p*(2*t) := by
  refine Nat.le_trans cost (Nat.mul_le_mul_right _ ?_)
  rw [Nat.mul_comm p t,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ debt

-- Each full private part has size m. The number of parts per block
-- is fixed. Round n-sized variable classes up to a multiple of m.
theorem shieldSize {blocks m n k p : Nat} (r : 2 ≤ p)
    (packing : blocks*m ≤ k*n) (scale : m^(p-1) ≤ k*n) :
    blocks*m^p ≤ (k*n)*(k*n) := by
  have split : m^p = m*m^(p-1) := by
    rw [Nat.mul_comm,← Nat.pow_succ,show (p-1).succ = p by omega]
  rw [split,← Nat.mul_assoc]
  exact Nat.mul_le_mul packing scale

theorem vertexCap {p m n : Nat} (r : 2 ≤ p) (pos : 0 < m)
    (large : n+1 ≤ m^(p-1)) :
    (n+1)*(p-1)+1 ≤ p*m^(p-1) ∧ n+1 ≤ m^p := by
  constructor
  · have h : (n+1)*(p-1)+1 ≤ (n+1)*p := by
      have eq : (n+1)*p = (n+1)*(p-1)+(n+1) := by
        rw [← Nat.mul_succ,show (p-1).succ = p by omega]
      omega
    rw [Nat.mul_comm p]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ large)
  exact Nat.le_trans large (Nat.pow_le_pow_right pos (by omega))

end RidgeCost
