import LiteralSwitch

/- At time i the window is [i,i+6D). The two possible incoming
   pairs share the first edge of each triangle. -/
namespace SlideClock
variable {B D i j s t u : Nat}
def active (D i t : Nat) := i ≤ t ∧ t < i+6*D
def span (a b c : Nat) := max a (max b c) - min a (min b c)

theorem step (pos : 0 < D) :
    (active D i t ∧ ¬active D (i+1) t ↔ t = i) ∧
    (active D (i+1) t ∧ ¬active D i t ↔ t = i+6*D) := by
  unfold active
  omega

theorem stay (h : D = 100*B) (p : i ≤ B)
    (l : D-3*B ≤ t) (r : t < 5*D+12*B) : active D i t := by
  unfold active
  omega

/-- j is a packet offset, zero for the only logic triangle. -/
theorem equalSpans (h : D = 100*B) (b : i+j < B)
    (l : D-2*B ≤ s) (r : s < D-B)
    (v : 5*D+B ≤ t) (w : t < 5*D+2*B) :
    span i (D+i-j) s = D-j ∧
    span (6*D+i) (5*D+i+j) t = D-j := by
  unfold span
  omega

theorem standby (h : D = 100*B)
    (m : 3*D ≤ u) (n : u < 3*D+B)
    (e : t < D+B ∨ 5*D ≤ t) : D < span u t s := by
  unfold span
  omega

theorem guard (h : D = 100*B) (b : i < B)
    (l : 5*D ≤ s) (r : s < 5*D+3*B) :
    span s (4*D+4*B+i) (5*D+4*B+i+1) = D+1 := by
  unfold span
  omega

/-- Below the logic radius each mobile event lacks at least one unit. -/
theorem blocked {k d : Nat} (p : d < D) (h : k ≥ 2)
    (a : Nat) (b : a ≤ k-1) : a + (if D ≤ d then 1 else 0) < k := by
  split <;> omega

/-- Only a live real socket can supply the last unit to the spoke. -/
theorem select (k : Nat) (h : 2 ≤ k) (row real dummy : Prop) (dead : ¬dummy) :
    k ≤ k-2 + LiteralSwitch.credit row + LiteralSwitch.credit real +
      LiteralSwitch.credit dummy ↔ row ∧ real := by
  simp [LiteralSwitch.credit,dead]
  by_cases a : row <;> by_cases b : real <;> simp [a,b] <;> omega
end SlideClock

namespace SlideClock
variable {B i d : Nat}

/-- A private right vertex has exactly k incident events. Failing
    compatibility of two of them precludes any k-level survivor there. -/
theorem gateGap {k : Nat} (a b : Fin k) (time : Fin k → Nat)
    (g : time a + d < time b) (s : Fin k → Prop)
    (h : ∀ x, s x → ∀ y, s y ∧ time y ≤ time x+d) : ∀ x, ¬s x := by
  intro x l
  have := (h a (h x l a).1 b).2
  omega

theorem clockGuard (u : i < B) :
    (98*B+i + d ≥ 198*B+i+1 ↔ 100*B < d) ∧
    (403*B+i-1 + d ≥ 503*B+i ↔ 100*B < d) ∧
    (420*B+i-1 + d ≥ 520*B+i ↔ 100*B < d) := by
  omega

theorem lastContact :
    (500*B+i + d ≥ 600*B+i ↔ 100*B ≤ d) := by
  omega

theorem ringCount {k a b c : Nat} (p : 3 ≤ k) (x : a ≤ 2) (y : b ≤ 1) (z : c ≤ k-3) :
    k ≤ a+b+c ↔ a = 2 ∧ b = 1 ∧ c = k-3 := by
  omega
end SlideClock
