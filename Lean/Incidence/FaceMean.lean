import FaceFront

namespace FaceMean
open FaceMass FaceSlice
open scoped Classical
variable {V W : Type} {D : List V} {a b r s u t n : Nat}

def mul : List V → (V → Nat) → Nat
  | [], _ => 1
  | x::L, f => f x * mul L f

theorem ones (L : List V) : mul L (fun _ => 1) = 1 := by
  induction L <;> simp_all only [mul,Nat.one_mul]

theorem positive (L : List V) {f : V → Nat} (h : ∀ x, 0 < f x) : 0 < mul L f := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons x L ih => exact Nat.mul_pos (h x) ih

theorem times (L : List V) (f h : V → Nat) :
    mul L (fun x => f x * h x) = mul L f * mul L h := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [mul,ih,mul,mul]; ac_rfl

theorem power (L : List V) (f : V → Nat) (n : Nat) :
    mul L (fun x => f x ^ n) = mul L f ^ n := by
  induction L with
  | nil => simp [mul]
  | cons x L ih => rw [mul,ih,mul,Nat.mul_pow]

theorem expon (L : List V) (n : Nat) (f : V → Nat) :
    mul L (fun x => n ^ f x) = n ^ sum L f := by
  induction L with
  | nil => simp [mul,sum]
  | cons x L ih => rw [mul,ih,sum,Nat.pow_add]

theorem order (L : List V) {f h : V → Nat} (i : ∀ x, f x ≤ h x) : mul L f ≤ mul L h := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih => exact Nat.mul_le_mul (i x) ih

theorem transpose (D : List V) (L : List W) (f : V → W → Nat) :
    mul D (fun x => mul L (f x)) = mul L (fun y => mul D (fun x => f x y)) := by
  induction D with
  | nil => exact (ones L).symm
  | cons x D ih =>
    rw [mul,ih]
    exact (times L (f x) (fun y => mul D (fun v => f v y))).symm

theorem pick (D : List V) (p : V → Prop) (n : Nat) :
    mul D (fun x => if p x then n else 1) = n ^ Mass.num D p := by
  rw [← indicator,← expon]
  congr 1
  funext x
  by_cases t : p x <;> simp [t]

theorem cancelPow (h : a^n ≤ b^n) (p : 0 < n) : a ≤ b :=
  Nat.le_of_not_gt fun t => Nat.not_le.mpr (Nat.pow_lt_pow_left t (Nat.ne_of_gt p)) h

/-- Discrete tangent bound for integer arithmetic and geometric means.
    The sequence u*(t/(t+1))^u has its maximum at t. -/
theorem tangent (t u : Nat) :
    u*t^u*(t+1)^t ≤ t*t^t*(t+1)^u := by
  by_cases h : u ≤ t
  · suffices z : ∀ j, u ≤ j → j ≤ t → u*t^u*(t+1)^j ≤ j*t^j*(t+1)^u from z t h (Nat.le_refl _)
    intro j l v
    induction l with
    | refl => exact Nat.le_refl _
    | @step j z ih =>
      have w : j*(t+1) ≤ (j+1)*t := by rw [Nat.mul_succ,Nat.succ_mul]; omega
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
      have := Nat.mul_le_mul_right (t^j*(t+1)^u) w
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_)) <;> ac_rfl
  have l : t ≤ u := by omega
  clear h
  induction l with
  | refl => exact Nat.le_refl _
  | @step j z ih =>
    have w : (j+1)*t ≤ j*(t+1) := by have k : t ≤ j := z; rw [Nat.mul_succ,Nat.succ_mul]; omega
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc (t*t^t)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
    have := Nat.mul_le_mul_right (t^j*(t+1)^t) w
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_)) <;> ac_rfl
end FaceMean
