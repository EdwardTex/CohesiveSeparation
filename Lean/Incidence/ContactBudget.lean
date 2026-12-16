import ContactScale

namespace ContactBudget
open ContactScale

-- Write the free exponent as k+1. For every filter, the tuple
-- T (a right-rooted arm), L (a left-rooted arm after the right
-- arms are gone), and R (remaining connectors, or base alone)
-- suffices to feed the common elimination order.
structure Bounds (T L R F : Nat) : Prop where
  left : L ≤ T
  rest : R ≤ T
  full : T ≤ F

theorem ordinary {c q h n k T L R F d : Nat}
    (b : 2^(k+1) ≤ c) (pos : 0 < q) (hk : 0 < k)
    (sq : grow c n ≤ q) (sh : grow c q ≤ h)
    (res : R ≤ c*q^(k+1)) (full : (h-2)^(k+1) ≤ F)
    (top : T ≤ c*q*h^k) (gap : d + q*(h-2)^k ≤ T)
    (rem : L ≤ d + c*n*h^k) : Bounds T L R F := by
  have hc := Nat.le_trans (Nat.pow_pos (n := k+1) (by decide : 0 < 2)) b
  have hh := Nat.le_trans (room pos hc) sh
  have bk := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ k)) b
  rw [Nat.pow_succ (h-2), Nat.mul_comm ((h-2)^k)] at full
  have shelf : c*q*h^k ≤ (h-2)*(h-2)^k := by
    have large : c * q * 2^k ≤ h-2 := by
      have u := Nat.mul_le_mul_left (c*q) bk
      have v : 4*(c*q*c) ≤ h := by
        rw [show 4*(c*q*c) = grow c q by unfold grow; ac_rfl]
        exact sh
      omega
    have prod := Nat.pow_le_pow_left (by omega : h ≤ 2*(h-2)) k
    rw [Nat.mul_pow] at prod
    have w := Nat.mul_le_mul_left (c*q) prod
    rw [← Nat.mul_assoc] at w
    exact Nat.le_trans w (Nat.mul_le_mul_right _ large)
  refine ⟨?_,?_,by omega⟩
  · have := expand bk sq hh
    omega
  · cases k with
    | zero => contradiction
    | succ k =>
      have u := Nat.mul_le_mul_left q (powerGap pos bk sh)
      rw [Nat.pow_succ q (k+1), show c*(q^(k+1)*q) = q*(c*q^(k+1)) by ac_rfl] at res
      omega

-- No internal transversal triangle of weight p+1. The second
-- component supplies the entire right-arm threshold in this case.
theorem boundary {c q h n k T L R F : Nat}
    (b : 2^(k+1) ≤ c) (hn : 0 < n) (sq : grow c n ≤ q)
    (sh : q ≤ h-2) (top : T = q^(k+1))
    (res : R ≤ c*n^(k+1)) (rem : L ≤ c*n^(k+1))
    (full : (h-2)^(k+1) ≤ F) : Bounds T L R F := by
  have u := powerGap hn b sq
  have v := Nat.pow_le_pow_left (Nat.sub_le q 2) (k+1)
  have w := Nat.pow_le_pow_left sh (k+1)
  exact ⟨by omega,by omega,by omega⟩

end ContactBudget
