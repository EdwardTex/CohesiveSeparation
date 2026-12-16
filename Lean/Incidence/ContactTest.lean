import Std

namespace ContactTest

structure Shape where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def weight (s : Shape) := s.a + s.b + s.c
def legal (p : Nat) (s : Shape) :=
  1 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ s.c ∧ s.b + s.c ≤ p

def foot (s : Shape) := s.a = 1 ∧ s.b = 1
def works (F : List Shape) :=
  F.any fun s => decide (s.a = 1 ∧ s.b = 1) &&
    F.all fun t => decide (weight s ≤ weight t)

def least (F : List Shape) (s : Shape) :=
  s ∈ F ∧ ∀ t, t ∈ F → weight s ≤ weight t

theorem criterion (F : List Shape) :
    works F = true ↔ ∃ s, least F s ∧ foot s := by
  simp only [works, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, least, foot]
  constructor
  · rintro ⟨s,a,b,c⟩
    exact ⟨s,⟨a,c⟩,b⟩
  rintro ⟨s,⟨a,c⟩,b⟩
  exact ⟨s,a,b,c⟩

theorem minimum (F : List Shape) (ne : F ≠ []) : ∃ s, least F s := by
  induction F with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs
      exact ⟨x, by simp [least]⟩
    obtain ⟨s,m,u⟩ := ih e
    by_cases h : weight x ≤ weight s
    · refine ⟨x, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|l
      · exact Nat.le_refl _
      exact Nat.le_trans h (u y l)
    refine ⟨s, by simp [m], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|l
    · omega
    exact u y l

theorem available {p : Nat} {s : Shape} (l : legal p s) :
    weight s ≤ 2*p ∧ (foot s → weight s ≤ p+1) := by
  unfold legal at l
  unfold weight foot
  omega

theorem deficit {p : Nat} {F : List Shape} {s t : Shape}
    (lo : least F s) (fail : works F = false)
    (mem : t ∈ F) (use : foot t) (l : legal p t) :
    2*p - weight t + 1 ≤ 2*p - weight s := by
  have h := lo.2 _ mem
  have ne : weight s ≠ weight t := by
    intro eq
    have yes := (criterion F).mpr ⟨t,⟨mem, fun i hi => eq ▸ lo.2 i hi⟩,use⟩
    simp [fail] at yes
  have := available l
  omega

-- A final full base has at least c n^d partners at each record.
-- A singleton base can use at most C m^(d-1) through the added part.
theorem separation {k n m L C a b : Nat} (size : m ≤ L*n)
    (initial : a ≤ C*m^k) (final : n^(k+1) ≤ b)
    (large : C*L^k < n) : a < b := by
  have h := Nat.mul_le_mul_left C (Nat.pow_le_pow_left size k)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at h
  have u := Nat.mul_lt_mul_of_pos_right large
    (Nat.pow_pos (n := k) (by omega : 0 < n))
  rw [Nat.pow_succ, Nat.mul_comm (n^k)] at final
  omega

theorem someStep (f : Nat → Nat) (n : Nat) (h : f 0 < f n) :
    ∃ i, i < n ∧ f i < f (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases j : f n < f (n+1)
    · exact ⟨n, Nat.lt_succ_self _, j⟩
    obtain ⟨i,b,t⟩ := ih (by omega)
    exact ⟨i,by omega,t⟩

end ContactTest
