import Std

namespace ContactScale

def grow (c n : Nat) := 4*c*c*n

theorem room {n c : Nat} (hn : 0 < n) (hc : 0 < c) : 4 ≤ grow c n := by
  exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ hc)
    (Nat.le_mul_of_pos_right _ hc)) (Nat.le_mul_of_pos_right _ hn)

theorem expand {c h n k m : Nat} (budget : 2^k ≤ c)
    (large : grow c n ≤ m) (space : 4 ≤ h) :
    c*n*h^k ≤ m*(h-2)^k := by
  have bound := Nat.pow_le_pow_left (by omega : h ≤ 2*(h-2)) k
  rw [Nat.mul_pow] at bound
  have b : c*n*2^k ≤ m := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ budget)
    apply Nat.le_trans _ large
    unfold grow
    have t : c*n*c ≤ 4*(c*n*c) := Nat.le_mul_of_pos_left _ (by decide)
    rw [show 4*c*c*n = 4*(c*n*c) by ac_rfl]
    exact t
  have u := Nat.mul_le_mul_left (c*n) bound
  rw [← Nat.mul_assoc] at u
  exact Nat.le_trans u (Nat.mul_le_mul_right _ b)

theorem powerGap {n h c k : Nat} (hn : 0 < n)
    (b : 2^(k+1) ≤ c) (size : grow c n ≤ h) :
    c*n^(k+1) ≤ (h-2)^(k+1) := by
  have pre := Nat.le_trans (Nat.pow_pos (n := k+1) (by decide : 0 < 2)) b
  have le := Nat.le_trans (room hn pre) size
  have nh : n ≤ h := Nat.le_trans (Nat.le_mul_of_pos_left _
    (show 0 < 4*c*c from Nat.mul_pos (Nat.mul_pos (by decide) pre) pre)) size
  have m := expand (h := h) (k := k+1) b size le
  rw [Nat.pow_succ h k] at m
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
  apply Nat.le_trans _ m
  have u := Nat.mul_le_mul_left (h*c*n) (Nat.pow_le_pow_left nh k)
  rw [Nat.pow_succ]
  rw [show h * (c * (n ^ k * n)) = h*c*n*n^k by ac_rfl,
      show c*n*(h^k*h) = h*c*n*h^k by ac_rfl]
  exact u

end ContactScale
