import FaceFacetGrowth

namespace FaceEventual
variable {m v b n c L q N t : Nat}

/-- Large used ground sets cost one extra unit after scaling. -/
theorem extra (h : m*(2*c+1) ≤ 2*n) (charge : n*t ≤ b*m)
    (pos : 0 < m) (p : 2*v ≤ t) : c*t+v ≤ b := by
  have z := Nat.le_trans (Nat.mul_le_mul_right t h) (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 charge)
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 c,
      Nat.mul_comm m,← Nat.mul_assoc 2 b] at z
  have r := Nat.le_of_mul_le_mul_right z pos
  omega

/-- If no optimum admits another independent choice, the normalized
    minimum increases by at least one fixed unit. -/
theorem climb (f : Nat → Nat) (base : L ≤ N)
    (step : ∀ i, N ≤ i → c*f i + c^(i+1-L) ≤ f (i+1) ∨ ∀ j, f (i+1+j) ≤ c^j*f (i+1))
    (r : Nat) : r*c^(N+r-L) ≤ f (N+r) ∨
      ∃ i, N ≤ i ∧ i ≤ N+r ∧ ∀ j, f (i+j) ≤ c^j*f i := by
  induction r with
  | zero => left; simp
  | succ r ih =>
    rcases ih with h|⟨i,z,a,y⟩
    · rcases step (N+r) (by omega) with t|t
      · left
        rw [← Nat.add_assoc,Nat.succ_mul,show N+r+1-L=N+r-L+1 by omega,
          Nat.pow_succ',Nat.mul_left_comm]
        rw [show N+r+1-L=N+r-L+1 by omega,Nat.pow_succ'] at t
        exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left c h) (Nat.le_refl _)) t
      exact .inr ⟨N+r+1,by omega,by omega,t⟩
    exact .inr ⟨i,z,by omega,y⟩

theorem steady (f : Nat → Nat) (hc : 0 < c) (base : L ≤ N)
    (upper : ∀ i, f i ≤ c^(i+q)) (growth : ∀ i, N ≤ i → c*f i ≤ f (i+1))
    (step : ∀ i, N ≤ i → c*f i + c^(i+1-L) ≤ f (i+1) ∨ ∀ j, f (i+1+j) ≤ c^j*f (i+1)) :
    ∃ i, N ≤ i ∧ i ≤ N+c^(L+q)+1 ∧ ∀ j, f (i+j)=c^j*f i := by
  let r := c^(L+q)+1
  rcases climb f base step r with h|⟨i,l,t,u⟩
  · have e := Nat.le_trans h (upper _)
    rw [show N+r+q=L+q+(N+r-L) by omega,Nat.pow_add] at e
    have := Nat.le_of_mul_le_mul_right e (Nat.pow_pos hc)
    unfold r at this; omega
  refine ⟨i,l,by unfold r at t; omega,fun j => Nat.le_antisymm (u j) ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (growth (i+j) (by omega))
end FaceEventual
