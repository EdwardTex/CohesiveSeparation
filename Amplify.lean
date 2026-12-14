import Std
namespace Amplify

def three (a b c : Bool) := a && b && c
def four (a b c d : Bool) :=
  (a || b) && (a || c) && (a || d) && (b || c) && (b || d) && (c || d)

theorem clauses3 : ∀ a b c, three a b c = true ↔
    3 ≤ [a,b,c].countP id := by decide
theorem clauses4 : ∀ a b c d, four a b c d = true ↔
    3 ≤ [a,b,c,d].countP id := by decide

-- Per layer cost estimates. The combinatorial justification of the hypotheses
-- is in the manuscript. The index r is one less than the number of levels.
theorem sandwich (low high : Nat) (s opt : Nat → Nat)
    (initLo : low ≤ s 0) (initHi : opt 0 ≤ high)
    (stepLo : ∀ i, low * s i ≤ s (i+1))
    (stepHi : ∀ i, opt (i+1) ≤ high * opt i) (r : Nat) :
    low^(r+1) ≤ s r ∧ opt r ≤ high^(r+1) := by
  induction r with
  | zero => simpa using And.intro initLo initHi
  | succ r ih =>
    constructor
    · rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left low ih.1) (stepLo r)
    · rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans (stepHi r) (Nat.mul_le_mul_left high ih.2)

-- Recovering an approximate cover after the root bound, epsilon=1/t.
theorem decode (t n tau c base : Nat)
    (hbase : 2*base = 49*n) (ht : n ≤ 2*tau)
    (big : 100*t + 100 ≤ tau)
    (h : (10*t)*(base+10*c) ≤ (10*t+1)*(base+10*tau+69)) :
    t*c ≤ (t+1)*tau := by
  have small : base ≤ 49*tau := by omega
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at h ⊢
  simp only [← Nat.mul_assoc, Nat.mul_comm t 10, Nat.mul_right_comm _ t 10,
    Nat.mul_right_comm _ t 69] at h
  rw [Nat.mul_assoc (10*10) t c, Nat.mul_assoc (10*10) t tau] at h
  omega
#print axioms clauses4
#print axioms sandwich
#print axioms decode
end Amplify
