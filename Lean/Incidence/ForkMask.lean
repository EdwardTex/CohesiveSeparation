import ForkCover

namespace ForkMask
open DeltaFamily ForkCover

variable {V : Type} {E A : SetOf V} {req base now : Family V}

-- Only changes seen in a feasible small seed need to be retained.
def seen (small : Family V) (F : SetOf V) :=
  ∃ T, small T ∧ active req now T ∧ sub F T

theorem preserve (small : Family V) (le : ∀ F, base F → now F)
    (a : small A) :
    active req now A ↔ active req
      (fun F => base F ∨ (now F ∧ seen (req:=req) (now:=now) small F)) A := by
  constructor
  · intro h F f m
    exact .inr ⟨h F f m,A,a,h,m⟩
  exact fun h F f m => (h F f m).elim (le F) And.left

-- If a list of earlier edits cannot lie in any one current face,
-- there is a missing record already in the union of their points.
theorem overflow (items : List (SetOf V))
    (pack : ∀ S, active req now S → (∀ F ∈ items, sub F S) → False) :
    ∃ G, req G ∧ ¬now G ∧ ∀ x, G x → ∃ F ∈ items, F x := by
  apply Classical.byContradiction
  intro n
  apply pack (fun x => ∃ F ∈ items, F x) _ (fun F h x t => ⟨F,h,t⟩)
  exact fun G r g => Classical.byContradiction fun bad => n ⟨G,r,bad,g⟩

-- Enumerating extensions from a nearly complete ridge is sufficient.
theorem locate {F : SetOf V} (subF : sub F A) (diff : ¬sub F E) :
    ∃ v, F v ∧ A v ∧ ¬E v ∧ sub (drop F v) A := by
  apply Classical.byContradiction
  intro no
  exact diff fun v m => Classical.byContradiction fun n =>
    no ⟨v,m,subF v m,n,fun x a => subF x a.1⟩

end ForkMask
