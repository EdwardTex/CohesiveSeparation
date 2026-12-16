import SectionRead
import ForkCover

namespace SectionCell
open DeltaFamily KnownGap ForkCover
variable {V : Type} {L : List (SetOf V)} {T : SetOf V}
    {x y : V} {base now req : Family V}

def minimal (L : List (SetOf V)) (T : SetOf V) :=
  uncovered L T ∧ ∀ x, T x → ∃ C ∈ L, sub (drop T x) C

-- The witness facet for x contains all other points of T.
theorem privateRow (h : minimal L T) (a : T x) :
    ∃ C ∈ L, ¬ C x ∧ ∀ y, T y → y ≠ x → C y := by
  obtain ⟨C,m,b⟩ := h.2 x a
  refine ⟨C,m,fun g => h.1 C m ?_,fun y t d => b y ⟨t,d⟩⟩
  intro y t
  by_cases e : y = x
  · exact e.symm ▸ g
  exact b y ⟨t,e⟩

def same (L : List (SetOf V)) (x y : V) :=
  ∀ C ∈ L, C x ↔ C y

theorem distinct (h : minimal L T) (a : T x) (b : T y) (m : same L x y) :
    x = y := by
  obtain ⟨C,k,n,g⟩ := privateRow h a
  exact Classical.byContradiction fun ne => n ((m C k).mpr (g y b (Ne.symm ne)))

-- Every class used by a tuple of size at least three is inside
-- an intersection of two distinct known facets.
theorem overlap {z : V} (h : minimal L T) (a : T x) (b : T y) (c : T z)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) :
    ∃ C ∈ L, ∃ D ∈ L, C ≠ D ∧ ∀ u, same L x u → C u ∧ D u := by
  obtain ⟨C,i,n,g⟩ := privateRow h b
  obtain ⟨D,j,_,k⟩ := privateRow h c
  exact ⟨C,i,D,j,fun eq => n (eq.symm ▸ k y b f),
    fun u s => ⟨(s C i).mp (g x a d),(s D j).mp (k x a e)⟩⟩

-- If all single deletions are feasible in the static table, every
-- omitted required record contains the entire tuple of outside points.
theorem ridge {A : SetOf V}
    (small : ∀ x, T x → active req base (union A (drop T x)))
    (cur : active req now (union A T)) (fail : ¬active req base (union A T)) :
    ∃ F, req F ∧ now F ∧ ¬base F ∧ sub T F ∧
      ∀ x, T x → sub (drop F x) (union A (drop T x)) := by
  have bad : ∃ F, req F ∧ sub F (union A T) ∧ ¬base F :=
    Classical.byContradiction fun n =>
      fail fun F r s => Classical.byContradiction fun g => n ⟨F,r,s,g⟩
  obtain ⟨F,r,s,n⟩ := bad
  have cut : ∀ x, sub (drop F x) (union A (drop T x)) :=
    fun x y m => (s y m.1).imp_right (fun t => ⟨t,m.2⟩)
  refine ⟨F,r,cur _ r s,n,?_,fun x _ => cut x⟩
  intro x t
  apply Classical.byContradiction
  intro g
  exact n (small x t F r (fun y b => cut x y ⟨b,fun e => g (e ▸ b)⟩))

end SectionCell
