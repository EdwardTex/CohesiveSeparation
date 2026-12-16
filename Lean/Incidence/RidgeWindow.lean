import RidgeJoin

namespace RidgeWindow
open DeltaFamily RidgeJoin
variable {R V : Type}

-- Each scan has one arm restricted to previous edits. Other arms
-- contain all earlier records. The selected list may be any arm.
theorem fromAny [DecidableEq R] (arms : SetOf R) (cur extra : R → V → Prop)
    (chosen : R → R) (allowed : ∀ r, arms r → arms (chosen r))
    (w : V) :
    ((∃ r, arms r ∧ extra r w) ∧ join arms cur w) ↔
    ∃ r, arms r ∧
      (if chosen r = r then extra r w else cur (chosen r) w) ∧
      extra r w ∧ join arms cur w := by
  constructor
  · rintro ⟨⟨r,a,g⟩,j⟩
    refine ⟨r,a,?_,g,j⟩
    split
    · exact g
    exact j _ (allowed _ a)
  exact fun ⟨r,a,_,g,j⟩ => ⟨⟨r,a,g⟩,j⟩

-- A rank ticket for a scan is in each final relation. The witness
-- associated with a ticket may be different on different arms.
theorem tickets {E : Type} (arms : E → SetOf R)
    (scan : E → Nat) (degree : R → Nat)
    (short : ∀ e r, arms e r → scan e ≤ degree r)
    (e : E) (k : Nat) (a : k < scan e) :
    ∀ r, arms e r → k < degree r :=
  fun r g => Nat.lt_of_lt_of_le a (short e r g)

theorem rectangular {n s k : Nat} :
    (n*s^(k+1)*n)^(k+2) =
      (n*s^(k+1))^2 * (n^2*s^k)^(k+1) := by
  simp only [Nat.mul_pow,← Nat.pow_mul]
  have b : (k+1)*(k+2) = (k+1)*2+k*(k+1) := by
    rw [Nat.mul_comm k (k+1),Nat.mul_comm (k+1) 2, Nat.mul_comm (k+1) k]
    rw [← Nat.add_mul,Nat.add_comm 2 k,Nat.mul_comm (k+1) (k+2)]
  rw [b,Nat.pow_add s,show 2*(k+1) = (k+1)*2 by omega]
  have h : n^(k+2) * n^(k+2) = n^2 * n^((k+1)*2) := by
    rw [← Nat.pow_add,← Nat.pow_add,show k+2+(k+2) = 2+(k+1)*2 by omega]
  rw [Nat.mul_right_comm (n^(k+2)) _ (n^(k+2)),h]
  ac_rfl

-- A round checks one rectangle per block pair. Only a positive
-- rectangle can force discarding a partially used history.
theorem batches {total full width resets positives pairs queries budget : Nat}
    (split : total = full+resets)
    (used : full*width ≤ queries)
    (aborted : resets ≤ positives+pairs)
    (cost : Nat) (price : cost ≤ total*budget) :
    cost*width ≤ queries*budget+(positives+pairs)*budget*width := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ price) ?_
  rw [split,Nat.add_mul,Nat.add_mul,Nat.mul_right_comm full]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ used)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ aborted))

end RidgeWindow
