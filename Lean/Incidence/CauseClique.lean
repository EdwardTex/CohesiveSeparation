import Std
namespace CauseClique
variable {V C : Type}

-- Variables and clauses index distinct parts. A clause occurrence
-- (v,b) is adjacent to a truth-value vertex iff it does not contradict it.
def agrees (u : V × Bool) (v : V × Bool) :=
  u.1 = v.1 → u.2 = v.2

def accepts (enabled : V → Prop) (literal : C → V × Bool → Prop) :=
  ∃ a : V → Bool, (∀ v, a v = true → enabled v) ∧
    ∀ c, ∃ u, literal c u ∧ a u.1 = u.2

def transversal (enabled : V → Prop) (literal : C → V × Bool → Prop) :=
  ∃ a : V → Bool, ∃ select : C → V × Bool,
    (∀ v, a v = true → enabled v) ∧
    (∀ c, literal c (select c)) ∧
    (∀ v c, agrees (v, a v) (select c)) ∧
    (∀ c d, agrees (select c) (select d))

theorem assignment (e : V → Prop) (l : C → V × Bool → Prop) :
    accepts e l ↔ transversal e l := by
  constructor
  · rintro ⟨a,h,k⟩
    let f := fun c => Classical.choose (k c)
    have p (c) : l c (f c) ∧ a (f c).1 = (f c).2 := Classical.choose_spec (k c)
    refine ⟨a,f,h,fun c => (p c).1,?_,?_⟩
    · intro v c m
      exact (congrArg a m).trans (p c).2
    · intro c d m
      exact (p c).2.symm.trans ((congrArg a m).trans (p d).2)
  · rintro ⟨a,f,h,k,d,_⟩
    exact ⟨a,h,fun c => ⟨f c,k c,d (f c).1 c rfl⟩⟩

-- In the biclique representation, missing even one sentinel forces
-- strictly fewer than k available original vertices on the omitted side.
def pairs (n : Nat) := n * (n - 1)

theorem bigger (a b : Nat) (lt : a < b) (two : 2 ≤ b) :
    pairs a < pairs b := by
  unfold pairs
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (by omega : a-1 ≤ b-1))
    (Nat.mul_lt_mul_of_pos_right lt (by omega))

theorem tight (n s k originals markers right : Nat)
    (nk : k ≤ n) (two : 2 ≤ k)
    (rows : n-k+s ≤ originals+markers) (cap : markers ≤ s)
    (cols : pairs k ≤ 2*right) (bound : 2*right ≤ pairs (n-originals)) :
    markers = s ∧ originals = n-k ∧ 2*right = pairs k := by
  have lower : k ≤ n-originals := Nat.le_of_not_lt fun h =>
    (Nat.not_le_of_lt (bigger _ _ h two)) (Nat.le_trans cols bound)
  have eq : n-originals = k := by omega
  rw [eq] at bound
  omega

end CauseClique
