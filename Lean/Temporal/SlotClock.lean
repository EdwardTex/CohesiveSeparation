namespace SlotClock

def fits (d a b c : Nat) := max a (max b c) ≤ min a (min b c) + d

def strict (d a b c : Nat) :=
  fits d a b c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c

def slot (w : Nat) (i : Bool) := if i then w else 0

theorem fan {d : Nat} (h : 0 < d) (i : Bool) : fits d 1 (slot (d+1) i) 1 := by
  cases i <;> simp [slot,fits] <;> omega

theorem select {d : Nat} (h : 0 < d) (i j : Bool) :
    fits d 1 (slot (d+1) i) (slot (d+1) j) ↔ i = j := by
  cases i <;> cases j <;> simp [slot,fits] <;> omega

theorem distinct {d : Nat} (h : 2 ≤ d) (i j : Bool) :
    strict d 1 (slot d i) (slot d (!j)) ↔ i = j := by
  cases i <;> cases j <;> simp [slot,strict,fits] <;> omega

theorem threshold {d m : Nat} (h : m ≤ d) (r : Nat) :
    fits r 0 m d ↔ d ≤ r := by
  unfold fits
  omega

theorem noWindow {d w : Nat} (h : w ≤ d) (t a : Nat)
    (lo : a ≤ t) (hi : t + d < a + w) : False := by omega

end SlotClock
