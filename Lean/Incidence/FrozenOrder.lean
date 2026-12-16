import FaceSlice

/- Clique coefficients of the two obstructions and the cost of a
   simultaneous reserve for vertex supports of several arities. -/
namespace FrozenOrder
open FaceSlice
variable {m k n j a d b : Nat}

def square (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => bin n 1 + 4
  | j+2 => bin n (j+2) + 4 * bin n (j+1) + 4 * bin n j

theorem triple (h : k ≤ m) :
    bin (m+1) (k+1) < bin m (k+1) + 2 * bin m k := by
  rw [bin]
  have := pos h
  omega

theorem difference (n j : Nat) :
    square n (j+3) + bin n j = bin (n+3) (j+3) + bin (n+1) (j+2) := by
  simp only [square,bin]
  simp only [Nat.reduceAdd, Nat.add_assoc]
  omega

theorem first (n : Nat) : bin (n+3) 1 < square n 1 := by
  simp only [square,bin]
  simp only [Nat.reduceAdd, Nat.add_assoc]
  omega

theorem second (n : Nat) : bin (n+3) 2 < square n 2 := by
  simp only [square,bin]
  simp only [Nat.reduceAdd, Nat.add_assoc]
  omega

theorem stepRatio (h : j ≤ n) :
    bin n (j+1) * (j+1) = (n-j) * bin n j := by
  have t := ratio n j
  rw [bin,Nat.add_mul,Nat.succ_mul,Nat.mul_succ (bin n j),Nat.mul_comm (bin n j) j] at t
  have p := Nat.add_mul (n-j) j (bin n j)
  rw [Nat.sub_add_cancel h] at p
  omega

theorem exactCut (h : j ≤ n) :
    bin (n+3) (j+3) < square n (j+3) ↔ (j+2)*(j+1) < (n+1)*(n-j) := by
  have t := difference n j
  have p := pos h
  have z : bin (n+1) (j+2) * ((j+2)*(j+1)) = (n+1)*(n-j) * bin n j := by
    rw [← Nat.mul_assoc,ratio,Nat.mul_assoc,stepRatio h,Nat.mul_assoc]
  have a : bin (n+3) (j+3) < square n (j+3) ↔ bin n j < bin (n+1) (j+2) := by omega
  rw [a]
  have q : 0 < (j+2)*(j+1) := Nat.mul_pos (by omega) (by omega)
  constructor
  · intro l
    have r := Nat.mul_lt_mul_of_pos_right l q
    rw [z,Nat.mul_comm (bin n j)] at r
    exact Nat.lt_of_mul_lt_mul_right r
  · intro l
    have r := Nat.mul_lt_mul_of_pos_right l p
    rw [← z,Nat.mul_comm _ (bin n j)] at r
    exact Nat.lt_of_mul_lt_mul_right r

theorem scan (h : 2*k ≤ m) (lo : 3 ≤ m) (hk : 0 < k) :
    bin m k < square (m-3) k := by
  obtain ⟨n,rfl⟩ : ∃ n, m=n+3 := ⟨m-3,by omega⟩
  rw [Nat.add_sub_cancel]
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact first n
    | succ k =>
      cases k with
      | zero => exact second n
      | succ j =>
        apply (exactCut (by omega)).mpr
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show j+2 ≤ n+1 by omega))
          (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

-- Delete d distinguished points, charging each deleted k-subset to one point.
theorem damage (a d j : Nat) :
    bin (a+d) (j+1) ≤ bin a (j+1) + d * bin (a+d-1) j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,bin,Nat.succ_sub_one,Nat.succ_mul]
    have := Nat.mul_le_mul_left d (FaceSlice.mono j (show a+d-1 ≤ a+d by omega))
    omega

theorem reserve (hd : 0 < d) (h : d*(j+1)*2 ≤ a+d) :
    bin (a+d) (j+1) ≤ 2 * bin a (j+1) := by
  have lt : 0 < a+d := by omega
  have r : bin (a+d) (j+1) * (j+1) = (a+d)*bin (a+d-1) j := by
    have := ratio (a+d-1) j
    rwa [Nat.sub_add_cancel lt] at this
  have le := Nat.mul_le_mul_right (bin (a+d-1) j) h
  rw [← r,Nat.mul_comm (d*(j+1)) 2,← Nat.mul_assoc 2 d (j+1),
      Nat.mul_assoc (2*d),Nat.mul_comm (j+1),← Nat.mul_assoc] at le
  have e := Nat.le_of_mul_le_mul_right le (by omega : 0 < j+1)
  rw [Nat.mul_assoc] at e
  have := damage a d j
  omega

-- Join a triple of independent points to a clique. At extension
-- order k=j+2 and clique size 2j+1 the extra contribution vanishes.
def threeParts (n : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => bin n (i+1) + 3 * bin n i

theorem surplus (n i : Nat) :
    threeParts n (i+2) + bin n i = bin (n+2) (i+2) + bin n (i+1) := by
  simp only [threeParts,bin]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

theorem balance (j : Nat) :
    threeParts (2*j+1) (j+2) = bin (2*j+1+2) (j+2) := by
  have r := stepRatio (show j ≤ 2*j+1 by omega)
  rw [show 2*j+1-j=j+1 by omega,Nat.mul_comm (j+1)] at r
  have e := Nat.eq_of_mul_eq_mul_right (by omega : 0 < j+1) r
  have s := surplus (2*j+1) j
  omega

theorem smaller (h : k < j+2) (p : 0 < k) :
    bin (2*j+1+2) k < threeParts (2*j+1) k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      generalize 2*j+1 = n
      simp only [threeParts,bin]
      simp only [Nat.reduceAdd]
      omega
    | succ i =>
      have z : i ≤ 2*j+1 := by omega
      have t := Nat.mul_lt_mul_of_pos_right (by omega : i+1 < 2*j+1-i) (pos z)
      rw [← stepRatio z,Nat.mul_comm (i+1)] at t
      have le := Nat.lt_of_mul_lt_mul_right t
      have s := surplus (2*j+1) i
      change bin (2*j+1+2) (i+2) < threeParts (2*j+1) (i+2)
      omega

end FrozenOrder
