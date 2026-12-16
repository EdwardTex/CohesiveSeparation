import Std

namespace MenuGuard
variable {I : Type}

def signal (want actual : Bool) := ((!want || actual), (!want && actual))

theorem quiet (d x : Bool) : signal d x = (true,false) ↔ d = x := by
  cases d <;> cases x <;> decide

theorem change (a b c d : Bool) (e : signal a b = signal c d) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [signal]

theorem bounds (a d : Bool) : (signal a d).2 ≤ d ∧ d ≤ (signal a d).1 := by
  cases a <;> cases d <;> decide

def one (i : I) := fun j => j = i

-- One-hot indicators distinguish both kinds of inconsistency and
-- recover the old and new symbol when there was a substitution.
theorem symbols {a b c d : I}
    (e : ∀ i, (one a i ↔ one b i) ∧ (one c i ↔ one d i) ∨
      (one a i ↔ one c i) ∧ (one b i ↔ one d i)) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  have u := e a
  have v := e b
  have w := e c
  have t := e d
  unfold one at *
  grind

-- The two reserve modes have a common answer only on singleton masks.
def reserve (side : Bool) (i : I) (D : I → Prop) :=
  if side then (one i,D) else (D,one i)

theorem overlap (q : (I → Prop) → Prop) (n : ∀ i, ¬q (one i))
    (b c : Bool) (i j : I) (D E : I → Prop)
    (h : reserve b i D = reserve c j E) : q D ↔ q E := by
  cases b <;> cases c <;> simp [reserve] at h <;> grind

theorem localLift (low high L E : Prop) (k : low → high) :
    (low ∨ (high ∧ (True ∨ (L ∧ E)))) ↔ high := by
  grind

theorem word (low high E : Prop) (h : low → E) (k : E → high) :
    (low ∨ (high ∧ (False ∨ (True ∧ E)))) ↔ E := by
  grind

end MenuGuard
