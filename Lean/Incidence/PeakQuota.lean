import PeakFreeze
import BiCoreBoundary

namespace PeakQuota
open BiLoss BiThreshold Cone BlockTools ButterflyBlock
variable {R C : Type} {G : Mat R C} {x : R} {y : C} {a b : Nat}

/- Either the old whole graph works, or every feasible solution
   using x would need too many columns outside the degree cap. -/
theorem band (D : C → Prop)
    (guard : good G a b (fun _ => True) (fun _ => True) ∨
      ((∀ j, D j → ¬Many b (BiLoss.flip (add G x y) j)) ∧
       ¬Many a (fun j => add G x y x j ∧ ¬D j))) :
    ¬changed G (add G x y) a b := by
  intro p
  rcases guard with g|⟨low,few⟩
  · obtain ⟨L,T,_,u⟩ := p
    exact u ⟨_,_,g,fun _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨L,T,h,l,_⟩ := need p
  apply few
  apply mono _ (h.1 x l)
  exact fun j t => ⟨t.2,fun d => low j d (mono (fun _ u => u.2) (h.2 j t.1))⟩

/- Shadow of the upper bound: if vertex histories have length at most
   two, a pair intersection only needs its base and four extra tests. -/
theorem intersection {I : Mat R C} (inc : ∀ i j, I i j → G i j)
    (r s : R) (c : C) :
    BiStream.common G r s c ↔ BiStream.common I r s c ∨
      ((G r c ∧ ¬I r c) ∧ G s c) ∨ ((G s c ∧ ¬I s c) ∧ G r c) := by
  unfold BiStream.common
  grind

end PeakQuota
