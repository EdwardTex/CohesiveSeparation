import BiStreamReplay

/- Finite exponent accounting for the block products and segment replay.
   The RAM implementation of these operations is a separate argument. -/
namespace BiStream
def threshold (k : Nat) := k^35
def epoch (k : Nat) := k^70
def heavy (k : Nat) := k^37
def block (k : Nat) := k^33

theorem scales (k : Nat) :
    epoch k = threshold k * threshold k ∧
    k^72 = threshold k * heavy k ∧
    heavy k = k^4 * block k ∧
    heavy k * block k = epoch k := by
  unfold epoch threshold block heavy
  simp only [←Nat.pow_add]
  repeat constructor

/- k = 2^a. At most k^12 products of squares of side k^33.
   One product has seven recursive products per level. -/
theorem products (a : Nat) :
    let k := 2^a
    (k^4)^3 * 7^(a*33) ≤ epoch k * threshold k := by
  have b : 7^33 ≤ 2^93 := by decide
  have t := Nat.pow_le_pow_left b a
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 33,Nat.mul_comm 93,Nat.pow_mul 2] at t
  dsimp only [epoch,threshold]
  apply Nat.le_trans (Nat.mul_le_mul_left _ t)
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact Nat.le_refl _

/- A active rows, q updates. At most three first hits per tracked
   pair. This is the accounting for old heavy rows, additional light
   rows that became active can be scanned directly on each update. -/
theorem reporting {k A q : Nat} (b : A * threshold k ≤ q) :
    3 * (A * heavy k) * block k ≤ 3 * q * threshold k := by
  obtain ⟨e,_,_,s⟩ := scales k
  rw [Nat.mul_assoc 3, Nat.mul_assoc A,s,e,←Nat.mul_assoc A,←Nat.mul_assoc 3]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)

theorem smaller (k : Nat) (h : 1 ≤ k) :
    (threshold k)^2 * k^2 = k^72 ∧ k^4 ≤ threshold k ∧ block k ≤ threshold k := by
  unfold threshold block
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact ⟨rfl,Nat.pow_le_pow_right h (by decide),Nat.pow_le_pow_right h (by decide)⟩
end BiStream
