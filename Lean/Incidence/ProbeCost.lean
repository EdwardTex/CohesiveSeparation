import Std

namespace ProbeCost
variable {I : Type}

def full (X : I → Bool → Prop) := ∀ i, X i true ∨ X i false
def conflict (X : I → Bool → Prop) := ∃ i, X i true ∧ X i false
def word (a : I → Bool) := fun i b => a i = b

theorem assignment (X : I → Bool → Prop) (h : full X) (n : ¬conflict X) :
    ∃ a, X = word a := by
  classical
  refine ⟨fun i => decide (X i true),?_⟩
  funext i b
  have m := h i
  have t : ¬(X i true ∧ X i false) := fun s => n ⟨i,s⟩
  cases b <;> by_cases y : X i true <;> simp [word,y]
  · exact fun z => t ⟨y,z⟩
  · exact m.resolve_left y

-- F tests full coverage. G tests contradictions, falsified clauses or a
-- private trigger. A counterexample to F -> G is a satisfying assignment.
theorem twoRows (bad : (I → Bool → Prop) → Prop) :
    (∃ X, full X ∧ ¬(conflict X ∨ bad X)) ↔ ∃ a, ¬bad (word a) := by
  constructor
  · rintro ⟨X,h,n⟩
    obtain ⟨a,rfl⟩ := assignment X h (fun p => n (Or.inl p))
    exact ⟨a,fun p => n (Or.inr p)⟩
  · rintro ⟨a,n⟩
    refine ⟨word a,?_,?_⟩
    · intro i
      simp [word]
    · rintro (⟨i,p,q⟩|t)
      · exact Bool.noConfusion (p.symm.trans q)
      · exact n t

-- QBF: all literal pairs are hit and the budget forces one choice per pair.
theorem obstruction (a b : I → Bool) :
    (∃ i, b i = !(a i)) ↔ b ≠ a := by
  constructor
  · rintro ⟨i,m⟩ rfl
    cases e : b i <;> simp [e] at m
  · intro n
    apply Classical.byContradiction
    intro no
    apply n
    funext i
    have h : b i ≠ !(a i) := fun e => no ⟨i,e⟩
    cases e : a i <;> cases t : b i <;> simp_all

-- A true postprocessing bit at the actual number of satisfiable queries
-- reduces the total cost by one. All lower indices automatically contribute.
theorem census (n i : Nat) (ok : Prop) :
    ((n > i ∨ (n = i ∧ ok)) ∧ ¬ (n > i)) ↔ (n = i ∧ ok) := by
  constructor
  · exact fun p => p.1.resolve_left p.2
  · exact fun p => ⟨Or.inr p,by omega⟩

end ProbeCost
