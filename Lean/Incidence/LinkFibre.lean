import LinkCopy

namespace LinkFibre
open DeltaFamily
variable {V : Type} {S T : SetOf V} {ρ : V → V}

def fibre (ρ : V → V) (S : SetOf V) (i : V) := S (ρ i)

/-- A first pass over the original list, then the inverse buckets
    excluding the points already emitted. -/
theorem split (h : sub S (fibre ρ S)) (z : V) :
    fibre ρ S z ↔ S z ∨ (∃ i, S i ∧ ρ z = i ∧ ¬S z) := by
  constructor
  · intro p
    by_cases n : S z
    · exact .inl n
    exact .inr ⟨ρ z,p,rfl,n⟩
  rintro (q|⟨i,a,r,_⟩)
  · exact h _ q
  unfold fibre
  rwa [r]

theorem firstPass (h : sub S (fibre ρ S)) (e : ∀ i, T i ↔ fibre ρ S i) : sub S T :=
  fun i p => (e i).mpr (h i p)

theorem unique (z i j : V) (p : ρ z = i) (q : ρ z = j) : i=j := p.symm.trans q

/-- Initial list entries, bucket openings, repeated entries, new entries.
    After the first pass, at most one repeat per initial point. -/
theorem budget (n starts repeats fresh : Nat)
    (a : starts ≤ n) (b : repeats ≤ n) :
    n+starts+repeats+fresh ≤ 3*(n+fresh) := by omega

/-- A FIFO released once every 2p ticks cannot be empty until the
    computation has halted, given this prefix bound. -/
theorem release (p work out done : Nat) (pos : 0 < p)
    (cost : work ≤ p*(out+1)) (tick : 2*p*(done+1) ≤ work) :
    done < out := by
  have h : p*(2*(done+1)) ≤ p*(out+1) := by
    rw [← Nat.mul_assoc,Nat.mul_comm p 2]
    exact Nat.le_trans tick cost
  have := Nat.le_of_mul_le_mul_left h pos
  omega

/-- At a depth-first prefix, charge completed branches to their leaves
    and open ones to the stack. Each answer owns at most b leaves. -/
theorem tree (nodes height leaves answers b : Nat)
    (path : nodes ≤ (height+1)*(leaves+1)) (dup : leaves ≤ b*answers) :
    nodes ≤ ((height+1)*(b+1))*(answers+1) := by
  rw [Nat.mul_assoc]
  apply Nat.le_trans path
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

end LinkFibre
