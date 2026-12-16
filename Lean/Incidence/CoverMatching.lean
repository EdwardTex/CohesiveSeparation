import Std

namespace CoverMatching

-- X is the set of unordered recipes. R is an antichain of clauses.
variable {X C A : Type}
def passes (R : C → X → Prop) (W : X → Prop) :=
  ∀ i, ∃ x, W x ∧ R i x

def maximalFailure (R : C → X → Prop) (W : X → Prop) :=
  ¬ passes R W ∧ ∀ V, (∀ x, W x → V x) → ¬ passes R V → ∀ x, V x → W x

theorem clause {R : C → X → Prop}
    (anti : ∀ i j, (∀ x, R i x → R j x) → i = j) (W : X → Prop) :
    maximalFailure R W ↔ ∃ i, ∀ x, W x ↔ ¬ R i x := by
  constructor
  · rintro ⟨n,top⟩
    obtain ⟨i,h⟩ := Classical.not_forall.mp n
    have m : ∀ x, W x → ¬ R i x := fun x w y => h ⟨x,w,y⟩
    have z : ¬ passes R (fun x => ¬R i x) := by
      intro f
      obtain ⟨x,k,l⟩ := f i
      exact k l
    exact ⟨i,fun x => ⟨m x,top _ m z x⟩⟩
  rintro ⟨i,w⟩
  constructor
  · intro f
    obtain ⟨x,k,l⟩ := f i
    exact (w x).mp k l
  intro V sub n
  obtain ⟨j,h⟩ := Classical.not_forall.mp n
  have eq : j = i := anti j i (fun x t => Classical.byContradiction fun no =>
    h ⟨x,sub x ((w x).mpr no),t⟩)
  subst j
  exact fun x v => (w x).mpr fun z => h ⟨x,v,z⟩

-- The quotient is by equality of complete rows, retaining loops.
def same (R : C → A → A → Prop) (b z : A) :=
  ∀ i c, R i b c ↔ R i z c

def matching (R : C → A → A → Prop) :=
  ∀ q a b z, ¬ R q a b → ¬ R q a z → same R b z

def covers (R : C → A → A → Prop) :=
  ∀ i b z c, R i b c → ¬ R i z c → ∀ q a, R q a b ∨ R q a z

theorem criterion (R : C → A → A → Prop) : matching R ↔ covers R := by
  constructor
  · intro h i b z c p n q a
    by_cases v : R q a b
    · exact .inl v
    exact .inr (Classical.byContradiction fun m => n ((h q a b z v m i c).mp p))
  intro h q a b z n m i c
  constructor
  · intro p
    exact Classical.byContradiction fun f => m ((h i b z c p f q a).resolve_left n)
  intro p
  exact Classical.byContradiction fun f => n ((h i z b c p f q a).resolve_left m)

end CoverMatching
