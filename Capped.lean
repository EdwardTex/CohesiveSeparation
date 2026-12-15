import Cone

/- An abstract certificate for all thresholds on a fixed snapshot.
   Ordinary objects are indexed by E, query objects by V. -/
namespace Capped
open Cone SilentCore
variable {V E : Type}
abbrev State (V E : Type) := Sum V E → Prop
abbrev Test (V E : Type) := Nat → State V E → State V E
def full (S : V → Prop) : State V E
  | .inl x => S x
  | .inr _ => True

def alive (F : Test V E) (k : Nat) (i : Sum V E) :=
  ∃ S : State V E, S i ∧ ∀ j, S j → F k S j

structure Certificate (G : Dig V) (F : Test V E) (K : Nat) (rank : Sum V E → Nat) : Prop where
  mono : ∀ k S T, (∀ i, S i → T i) → ∀ i, F k S i → F k T i
  readout : ∀ k, k ≤ K → ∀ S x, F k (full S) (.inl x) ↔ peel G k S x
  ordinary : ∀ k, k ≤ K → ∀ S e, F k (full S) (.inr e)
  ceiling : ∀ k, K < k → ∀ i, ¬ F k (fun j => rank i ≤ rank j) i

variable {F : Test V E} {G : Dig V} {K : Nat} {rank : Sum V E → Nat}
theorem upper (c : Certificate G F K rank) {k : Nat} {i : Sum V E}
    (h : alive F k i) : k ≤ K := by
  obtain ⟨S,p,ok⟩ := h
  apply Nat.le_of_not_gt
  intro gt
  induction i using (measure rank).wf.induction with
  | h i ih =>
    apply c.ceiling k gt i
    exact c.mono _ S _ (fun j q => Nat.le_of_not_gt (fun lt => ih j lt q)) i (ok i p)

theorem labels (c : Certificate G F K rank) (k : Nat) :
    (∀ e, alive F k (.inr e) ↔ k ≤ K) ∧
    (∀ x, alive F k (.inl x) ↔ k ≤ K ∧ coreAt G k x) := by
  constructor
  · intro e
    refine ⟨upper c,fun le => ⟨full (fun _ => False),trivial,?_⟩⟩
    rintro (x|f) p
    · exact False.elim p
    · exact c.ordinary _ le _ f
  · intro x
    constructor
    · intro h
      have le := upper c h
      obtain ⟨S,p,ok⟩ := h
      let U := fun y => S (.inl y)
      have inc : ∀ i, S i → full U i := by
        rintro (y|e) q
        · exact q
        · trivial
      exact ⟨le,U,p,fun y q => (c.readout k le U y).mp
        (c.mono _ S _ inc _ (ok _ q))⟩
    · rintro ⟨le,S,p,ok⟩
      refine ⟨full S,p,?_⟩
      rintro (y|e) q
      · exact (c.readout k le S y).mpr (ok y q)
      · exact c.ordinary k le S e
end Capped
