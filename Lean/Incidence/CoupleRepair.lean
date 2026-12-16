import CoupleTrace

namespace CoupleRepair
open DeltaFamily ForkCover CoupleGraph CoupleTrace

variable {V : Type} {req base cur : Family V} {E F G : SetOf V}

def ext (E F : SetOf V) : SetOf V := fun x => F x ∧ ¬ E x

-- If the earlier edit is disjoint, a third required record is
-- a mixed edit and fixes a nonempty proper subset of outside points.
theorem mixed (a : mask req base cur E F) (b : apart E F)
    (bad : ¬edge req base E F)
    (ue : ∀ G, req G → sub G E → G = E)
    (eqSize : ∀ G, req G → sub F G → G = F)
    (uf : ∀ G, req G → sub G F → G = F) :
    ∃ G, mask req base cur E G ∧ ¬apart E G ∧ sub (ext E G) F ∧
      (∃ v, ext E G v) ∧ (∃ y, F y ∧ ¬G y) := by
  obtain ⟨G,t,n,s⟩ := third a bad
  have outside : ∃ v, ext E G v :=
    Classical.byContradiction fun no => t.1.2.2.2
      (ue G t.1.1 (fun x h => Classical.byContradiction fun e => no ⟨x,h,e⟩))
  have privatePoint : ∃ v, G v ∧ E v :=
    Classical.byContradiction fun no => n (uf G t.1.1 (fun x h =>
      (s x h).resolve_left (fun e => no ⟨x,h,e⟩)))
  obtain ⟨x,k,z⟩ := privatePoint
  refine ⟨G,t,fun p => p x k z,fun y m => (s y m.1).resolve_left m.2,outside,?_⟩
  -- Equal record sizes are needed in the reverse direction as well.
  apply Classical.byContradiction
  intro no
  have c : sub F G := fun y h => Classical.byContradiction fun o => no ⟨y,h,o⟩
  exact b x ((eqSize G t.1.1 c) ▸ k) z

-- At outside size p-1 a different record on the same outside
-- set would repeat a ridge. Thus every obstruction drops a point.
theorem smaller (s : sub G (union E F))
    (ridge : ¬sub (ext E F) G) :
    sub (ext E G) (ext E F) ∧ ∃ x, ext E F x ∧ ¬G x := by
  exact ⟨fun y m => ⟨(s y m.1).resolve_left m.2,m.2⟩,
    Classical.byContradiction fun n => ridge fun x h =>
      Classical.byContradiction fun k => n ⟨x,h,k⟩⟩

theorem exponent {t u p : Nat} (b : t ≤ p) (drop : u < t) (lo : 2 ≤ u) :
    t-u-1 ≤ p-3 ∧ (t-u-1)+u+1 = t := by omega

end CoupleRepair
