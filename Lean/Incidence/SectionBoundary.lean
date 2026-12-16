import DeltaFamily

namespace SectionBoundary
open DeltaFamily
variable {V I : Type} {side : I → SetOf V} {core S : SetOf V}

def closed (side : I → SetOf V) : Family V := fun T => ∃ i, sub T (side i)
def opened (side : I → SetOf V) (core : SetOf V) : Family V :=
  fun T => closed side T ∨ sub T core

theorem boundary (cut : ∀ x, core x → ∃ i, sub (drop core x) (side i))
    (out : ∀ i, ¬sub core (side i)) :
    opened side core S ∧ ¬closed side S ↔ S = core := by
  constructor
  · rintro ⟨p,n⟩
    have s := p.resolve_left n
    apply antisym s
    intro x t
    obtain ⟨i,k⟩ := cut x t
    exact Classical.byContradiction fun h =>
      n ⟨i,fun y g => k y ⟨s y g,fun e => h (e ▸ g)⟩⟩
  rintro rfl
  exact ⟨.inr (reflSub _),fun ⟨i,h⟩ => out i h⟩

theorem old (sep : ∀ i j, sub (side i) (side j) → i = j) :
    maximal (closed side) S ↔ ∃ i, S = side i := by
  constructor
  · rintro ⟨⟨i,t⟩,k⟩
    exact ⟨i,antisym t (k _ ⟨i,reflSub _⟩ t)⟩
  rintro ⟨i,rfl⟩
  refine ⟨⟨i,reflSub _⟩,?_⟩
  rintro U ⟨j,a⟩ b
  exact (sep i j (comp b a)).symm ▸ a

theorem facets (sep : ∀ i j, sub (side i) (side j) → i = j)
    (out : ∀ i, ¬sub core (side i)) (spare : ∀ i, ¬sub (side i) core) :
    maximal (opened side core) S ↔ (∃ i, S = side i) ∨ S = core := by
  constructor
  · rintro ⟨p,k⟩
    rcases p with ⟨i,t⟩|t
    · exact .inl ⟨i,antisym t (k _ (.inl ⟨i,reflSub _⟩) t)⟩
    exact .inr (antisym t (k _ (.inr (reflSub _)) t))
  rintro (⟨i,rfl⟩|rfl)
  · refine ⟨.inl ⟨i,reflSub _⟩,?_⟩
    rintro U (⟨j,a⟩|a) b
    · exact (sep i j (comp b a)).symm ▸ a
    exact (spare i (comp b a)).elim
  refine ⟨.inr (reflSub _),?_⟩
  rintro U (⟨j,a⟩|a) b
  · exact (out j (comp b a)).elim
  exact a

-- Product of two independent complexes, using their traces on each side.
variable {W : Type} {P : Family V} {Q : Family W}
def productMax (P : Family V) (Q : Family W) (A : SetOf V) (B : SetOf W) :=
  P A ∧ Q B ∧ ∀ S T, P S → Q T → sub A S → sub B T → sub S A ∧ sub T B

theorem split {A : SetOf V} {B : SetOf W} :
    productMax P Q A B ↔ maximal P A ∧ maximal Q B := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,fun S s t => (h S B s b t (reflSub _)).1⟩,
      ⟨b,fun T s t => (h A T a s (reflSub _) t).2⟩⟩
  rintro ⟨a,b⟩
  exact ⟨a.1,b.1,fun S T s t g h => ⟨a.2 S s g,b.2 T t h⟩⟩

end SectionBoundary
