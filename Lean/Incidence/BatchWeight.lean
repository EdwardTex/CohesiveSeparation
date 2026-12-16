import SectionCode

namespace BatchWeight

-- At a new row only an equality between a sum containing that row
-- and a sum omitting that row could create a new collision.
theorem fresh (pairs : List (Nat × Nat)) :
    ∃ w ≤ pairs.length, ∀ p ∈ pairs, p.1 + w ≠ p.2 := by
  exact SectionCode.choose pairs (fun p i => p.1+i ≠ p.2)
    (by
      intro p _ i j a b
      simp at a b
      omega) id (fun _ _ h => h)

theorem preserve {a b w : Nat} {s t : Bool}
    (same : s = t → a ≠ b)
    (first : s = true → t = false → a+w ≠ b)
    (second : s = false → t = true → b+w ≠ a) :
    a + (if s then w else 0) ≠ b + (if t then w else 0) := by
  cases s <;> cases t <;> simp_all <;> omega

variable {X : Type}
def tally (w : X → Nat) (hit : X → Bool) (L : List X) :=
  ((L.filter hit).map w).sum

theorem join (w : X → Nat) (hit : X → Bool) (A B : List X) :
    tally w hit (A++B) = tally w hit A + tally w hit B := by
  induction A with
  | nil => simp [tally]
  | cons x A ih =>
    unfold tally at *
    cases h : hit x <;> simp only [List.cons_append, List.filter_cons,h, Bool.false_eq_true, ↓reduceIte,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

-- Old totals and a completed batch are read from separate arrays.
-- While the next array is being built we use the old totals and both logs.
theorem publish (w : X → Nat) (hit : X → Bool) (A B C : List X)
    {old batch : Nat} (x : old = tally w hit A) (y : batch = tally w hit B) :
    old + tally w hit (B++C) = (old+batch) + tally w hit C ∧
    (old+batch) + tally w hit C = tally w hit (A++B++C) := by
  simp [x,y,join,Nat.add_assoc]

theorem indicator (w : X → Nat) (hit : X → Bool) (L : List X) :
    tally w hit L = (L.map (fun x => if hit x then w x else 0)).sum := by
  unfold tally
  induction L with
  | nil => rfl
  | cons x L ih => cases h : hit x <;> simp [h,ih]

end BatchWeight
