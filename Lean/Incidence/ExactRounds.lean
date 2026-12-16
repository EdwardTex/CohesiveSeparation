import Std

namespace ExactRounds

-- Mark all coordinates requested in one round.
inductive Plan : Nat → Type where
  | nil : Plan 0
  | fork {d : Nat} (ask : Bool) (l r : Plan d) : Plan (d+1)

def cost {d : Nat} : Plan d → Nat
  | .nil => 0
  | .fork b l r => b.toNat + cost l + cost r

-- A perfect minor of height k using unasked nodes. Bypassing a node
-- fixes its direction. A height-zero child can be set to either output.
inductive Keeps : {d : Nat} → Plan d → Nat → Prop where
  | stop {d} (p : Plan d) : Keeps p 0
  | left {d k b} {l r : Plan d} : Keeps l k → Keeps (.fork b l r) k
  | right {d k b} {l r : Plan d} : Keeps r k → Keeps (.fork b l r) k
  | both {d k} {l r : Plan d} : Keeps l k → Keeps r k → Keeps (.fork false l r) (k+1)

theorem residual {d : Nat} (p : Plan d) (t : Nat)
    (q : cost p + 1 < 2^(t+1)) : Keeps p (d-t) := by
  induction p generalizing t with
  | nil => simpa using (Keeps.stop Plan.nil)
  | @fork d b l r il ir =>
    cases b
    · simp [cost] at q
      by_cases h : d < t
      · rw [Nat.sub_eq_zero_of_le (show d+1 ≤ t by omega)]
        exact Keeps.stop _
      rw [show d+1-t = d-t+1 by omega]
      exact Keeps.both (il t (by omega)) (ir t (by omega))
    · simp [cost] at q
      cases t with
      | zero => simp at q; omega
      | succ t =>
        rw [Nat.pow_succ] at q
        rw [show d+1-(t+1) = d-t by omega]
        by_cases h : cost l + 1 < 2^(t+1)
        · exact Keeps.left (il t h)
        · exact Keeps.right (ir t (by omega))

-- Supporting line at a for 2^x, attaining equality at a and a+1.
theorem tangent (a x : Nat) : 2^a * (1+x) ≤ 2^x + 2^a * a := by
  by_cases h : x < a
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (show 1+x ≤ a by omega)) (Nat.le_add_left _ _)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have e : 1+t ≤ 2^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ]; omega
  rw [show 1+(a+t) = 1+t+a by omega, Nat.mul_add, Nat.pow_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _

theorem balanced (a : Nat) (xs : List Nat) :
    2^a * (xs.length + xs.sum) ≤
    (xs.map (fun x => 2^x - 1)).sum + xs.length + 2^a * a * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := tangent a x
    have z : 0 < 2^x := Nat.two_pow_pos x
    simp only [List.length_cons, List.sum_cons, List.map_cons]
    rw [show xs.length + 1 + (x + xs.sum) = xs.length + xs.sum + (1+x) by omega,
      Nat.mul_add, Nat.mul_succ (2^a * a)]
    omega

end ExactRounds
