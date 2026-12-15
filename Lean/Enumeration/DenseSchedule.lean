import Std

/- Polynomial-delay scheduling. C t counts distinct outputs through
   candidate t, L is the actual final candidate. Positions do not count
   attempts to read past the end. -/
namespace DenseSchedule
abbrev Pos := Nat → Nat

def cut (p : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => p * 2^i
def endAt (p L i : Nat) := min L (cut p (i+1))
def credit (p : Nat) (C a : Pos) (i : Nat) := C (a i) - C (cut p i)
def lower (p : Nat) (C a : Pos) : Nat → Nat
  | 0 => 0
  | i+1 => lower p C a i + credit p C a i

/- Once a smaller index returns, every unfinished higher index
   has used its full budget. No output of a completed simulation
   may be skipped in its own assigned interval. -/
structure Round (p L : Nat) (C a b : Pos) (j : Nat) : Prop where
  mono : ∀ i, a i ≤ b i
  one : ∀ i, credit p C b i = credit p C a i + if j = i then 1 else 0
  spend : ∀ i, j < i → b i < endAt p L i → a i + 2*p ≤ b i

inductive Reach (p L : Nat) (C : Pos) : Pos → Prop
  | start : Reach p L C (fun _ => 0)
  | step {a b j} : Reach p L C a → Round p L C a b j → Reach p L C b
  | drain {a b} : Reach p L C a → (∀ i, a i ≤ b i) → (∀ i, credit p C b i = credit p C a i) → Reach p L C b

variable {p L i j : Nat} {C a b : Pos}

theorem advance (h : Round p L C a b j) (i : Nat) :
    lower p C b i = lower p C a i + if j < i then 1 else 0 := by
  induction i with
  | zero => simp [lower]
  | succ i ih =>
    rw [lower,ih,h.one,lower]
    split <;> split <;> split <;> omega

theorem budget (z : C 0 = 0) (h : Reach p L C a)
    (u : a i < endAt p L i) : 2*p * lower p C a i ≤ a i := by
  induction h with
  | start =>
    have l : lower p C (fun _ => 0) i = 0 := by
      clear u
      induction i with
      | zero => rfl
      | succ i ih =>
        simp [lower,credit,z]
        exact ih
    simp [l]
  | @drain a b _ inc flat ih =>
    have k := inc i
    have eq : lower p C b i = lower p C a i := by
      clear k ih u
      induction i with
      | zero => rfl
      | succ i g => rw [lower,g,flat,lower]
    rw [eq]
    exact Nat.le_trans (ih (by omega)) k
  | @step a b j _ r ih =>
    have m := r.mono i
    have f := ih (by omega)
    rw [advance r]
    split
    next q =>
      rw [Nat.mul_add,Nat.mul_one]
      have := r.spend i q u
      omega
    · simp; omega

theorem accounted (mon : ∀ x y, x ≤ y → C x ≤ C y) (z : C 0 = 0)
    (i : Nat) (done : ∀ j, j < i → a j = endAt p L j) :
    lower p C a i = C (min L (cut p i)) := by
  induction i with
  | zero => simp [lower,cut,z]
  | succ i ih =>
    rw [lower,ih (fun j t => done j (by omega)),credit,done i (by omega),endAt]
    have next : cut p i ≤ cut p (i+1) := by
      cases i with
      | zero => simp [cut]
      | succ i => simp only [cut,Nat.pow_succ,←Nat.mul_assoc]; omega
    by_cases t : cut p i ≤ L
    · have := mon (cut p i) (min L (cut p (i+1))) (by omega)
      rw [Nat.min_eq_right t]
      omega
    · have := mon L (cut p i) (by omega)
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      omega

/- If the first simulator finished, no later one can still be
   unfinished. The first cannot need a second full budget. -/
theorem finish (mon : ∀ x y, x ≤ y → C x ≤ C y) (z : C 0 = 0)
    (dense : ∀ t, t ≤ L → t ≤ p * C t) (h : Reach p L C a)
    (cap : ∀ i, a i ≤ endAt p L i) (base : a 0 = endAt p L 0) (i : Nat) :
    a i = endAt p L i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact base
    | succ i =>
      apply Nat.le_antisymm (cap _)
      apply Nat.le_of_not_gt
      intro short
      have prev := accounted mon z (i+1) ih
      have b := budget z h short
      rw [prev,Nat.mul_assoc] at b
      have g := dense (min L (cut p (i+1))) (by omega)
      have d : cut p (i+1+1) = 2 * cut p (i+1) := by
        simp only [cut,Nat.pow_succ,← Nat.mul_assoc]; ac_rfl
      unfold endAt at short
      omega
end DenseSchedule
