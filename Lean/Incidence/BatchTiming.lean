import Std

namespace BatchTiming

-- One query per slot on every reference input. Time is zero based.
-- The final code may repeat all earlier answers.
structure Run (S Y : Type) (last : Nat) where
  stage : S → Nat
  time : Y → S → Nat
  bounded : ∀ y s, time y s ≤ last
  ans : Y → S → Bool
  flag : Y → S → Bool
  choice : Y → S → Bool
  causal : ∀ y z s, (∀ u, time y u < time y s → ans y u = ans z u) →
    flag y s = flag z s ∧ choice y s = choice z s
  hidden : ∀ y s, 0 < stage s → ∃ z, flag y s ≠ flag z s ∧
    ∀ u, stage u + 1 < stage s → ans y u = ans z u
  -- Each nonfinal game slot has a child that requires its reply.
  chain : S → Prop
  child : ∀ y s, chain s → stage s < last →
    ∃ t z, chain t ∧ stage t = stage s + 1 ∧ flag y t ≠ flag z t ∧
      ∀ u, stage u < last → u ≠ s → ans y u = ans z u

variable {S Y : Type} {last : Nat} (a : Run S Y last)

theorem noEarly (y : Y) (s : S) : a.stage s ≤ a.time y s := by
  suffices h : ∀ k u, a.time y u < k → a.stage u ≤ a.time y u from
    h (a.time y s + 1) s (by omega)
  intro k
  induction k with
  | zero => intro u h; omega
  | succ k ih =>
    intro u hu
    apply Classical.byContradiction
    intro h
    obtain ⟨z,n,e⟩ := a.hidden y u (by omega)
    apply n
    apply (a.causal y z u ?_).1
    intro v hv
    have := ih v (by omega)
    exact e v (by omega)

theorem onTime (y : Y) (s : S) (h : a.chain s) : a.time y s = a.stage s := by
  have m := noEarly a y s
  suffices hi : ∀ k u, a.chain u → last ≤ a.stage u + k → a.time y u ≤ a.stage u by
    have := hi last s h (by omega)
    omega
  intro k
  induction k with
  | zero =>
    intro u _ e
    have := a.bounded y u
    omega
  | succ k ih =>
    intro u hu e
    by_cases l : a.stage u < last
    · obtain ⟨t,z,ht,d,n,c⟩ := a.child y u hu l
      have m' := ih t ht (by omega)
      have b := a.bounded y t
      apply Classical.byContradiction
      intro late
      apply n
      apply (a.causal y z t ?_).1
      intro v hv
      have := noEarly a y v
      exact c v (by omega) (by intro r; subst v; omega)
    · have := a.bounded y u
      omega

theorem strategy (y z : Y) (s : S) (h : a.chain s)
    (e : ∀ v, a.stage v < a.stage s → a.ans y v = a.ans z v) :
    a.choice y s = a.choice z s := by
  apply (a.causal y z s ?_).2
  intro v hv
  have := noEarly a y v
  rw [onTime a y s h] at hv
  exact e v (by omega)

end BatchTiming
