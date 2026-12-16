import Std

namespace SparseBudget

-- During the first t updates each query inspects the log. Afterwards
-- the sum of all touched endpoint degrees pays for the replay.
theorem prefixCost {m n t u w : Nat} (size : n ≤ t*u) (small : t ≤ u)
    (early : m ≤ t → w ≤ m*m) (late : t < m → w ≤ n) :
    w ≤ m*u := by
  by_cases h : m ≤ t
  · exact Nat.le_trans (early h) (Nat.mul_le_mul_left _ (Nat.le_trans h small))
  exact Nat.le_trans (late (by omega)) (Nat.le_trans size
    (Nat.mul_le_mul_right _ (by omega)))

theorem flushCost {m n t u w : Nat} (size : n ≤ t*u)
    (early : m ≤ t → w = 0) (late : t < m → w ≤ n) :
    w ≤ m*u := by
  by_cases h : m ≤ t
  · rw [early h]
    exact Nat.zero_le _
  exact Nat.le_trans (late (by omega)) (Nat.le_trans size
    (Nat.mul_le_mul_right _ (by omega)))

-- Each membership in a static neighbourhood pays at most d times.
theorem incidence {A : Type} (xs : List A) (deg spent : A → Nat)
    (d : Nat) (cap : ∀ x, spent x ≤ d*deg x) :
    (xs.map spent).sum ≤ d*(xs.map deg).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (cap x) ih

-- Point growth under zero losses only requires the union of
-- the two endpoint stars. All history can be replaced by first touches.
theorem touched {V : Type} (old active : V → Prop) (seen : V → V → Prop)
    (entered : V → Prop) (v : V)
    (growth : entered v ↔ active v ∨ ∃ x, active x ∧ seen v x)
    (same : ¬ active v → ∀ x, seen v x ↔ old x) :
    entered v ↔ active v ∨ ∃ x, active x ∧ old x := by
  by_cases h : active v
  · simp [growth,h]
  simp [growth,h,same h]

end SparseBudget
