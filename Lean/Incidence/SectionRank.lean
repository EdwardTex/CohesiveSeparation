import SectionRead
import ForkCover

namespace SectionRank
open DeltaFamily RankJoin KnownGap
variable {V : Type} {P : Family V} {J : List (SetOf V)} {r : Nat}

-- A cover by the listed faces bounds the size of minimal obstructions.
theorem width (h : hereditary P) (sound : ∀ U ∈ J, P U)
    (cover : ∀ S, P S → ∃ U ∈ J, sub S U) (b : J.length ≤ r) : rank P r := by
  intro S n
  obtain ⟨D,sz,m,g⟩ := ForkCover.separate J S
  refine ⟨D,Nat.le_trans sz b,m,?_⟩
  intro a
  obtain ⟨U,u,s⟩ := cover _ a
  exact n (h _ _ (g U u s) (sound U u))

-- In a link of width w, any tuple of more than w distinct
-- points is certified by its one-point deletions.
theorem wide {S : SetOf V} (w : rank P r) (h : hereditary P)
    (large : ∀ D : List V, D.length ≤ r → ∃ x, S x ∧ x ∉ D)
    (small : ∀ x, S x → P (drop S x)) : P S := by
  apply Classical.byContradiction
  intro n
  obtain ⟨D,b,m,k⟩ := w S n
  obtain ⟨x,a,i⟩ := large D b
  exact k (h _ _ (fun y t => ⟨m y t,fun e => i (e ▸ t)⟩) (small x a))

-- Knowing the small tuples allows an adaptive decoder to maintain
-- a list of distinct facets. Each successful round spends one slot.
def doneAt (P : Family V) (J : List (SetOf V)) :=
  ∀ S, maximal P S → S ∈ J

theorem stop {Q : Family V} (h : hereditary P) (eq : SectionRead.agree P Q r)
    (b : J.length ≤ r) (sound : ∀ U ∈ J, maximal P U)
    (stop : ∀ D : List V, D.length ≤ r → Q (pts D) → ¬uncovered J (pts D)) :
    doneAt P J := by
  intro T t
  apply Classical.byContradiction
  intro n
  obtain ⟨D,l,g,a⟩ := SectionRead.find h t sound n b eq
  exact stop D l g a

-- A tight example opens an unadorned boundary to a single simplex.
theorem simplex {S T : SetOf V} : maximal (fun A => sub A S) T ↔ T = S := by
  constructor
  · intro m
    exact antisym m.1 (m.2 S (reflSub _) m.1)
  rintro rfl
  exact ⟨reflSub _,fun _ a _ => a⟩

end SectionRank
