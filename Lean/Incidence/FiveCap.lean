import FiveTrace

namespace FiveCap
open BlendUnit RelayJoin FiveRead FivePrune QuietHit
variable {V : Type} {A : SetE V} {B E : Edge V}

def triple (A : SetE V) (E : Edge V) :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ promoted A E x ∧ promoted A E y ∧ promoted A E z

theorem lift (site : Site A B E) (onBit : kept (put A E) E)
    (h : many A B) : triple A E := by
  have step : ∀ f, missing A B f → promoted A E f :=
    fun f m => ⟨m.2.1,m.2.2,complete site _ m.1 onBit⟩
  obtain ⟨x,y,z,u,v,w,a,b,c⟩ := h
  exact ⟨x,y,z,u,v,w,step _ a,step _ b,step _ c⟩

theorem localChange (h : tight A B E) (f : Edge V) (k : promoted A E f) :
    missing A B f := ⟨(h _ k.2.2).resolve_left k.2.1,k.1,k.2.1⟩

theorem cap (site : Site A B E) (d : dichotomy A B E) :
    triple A E ↔ (touch A B ∨ feasible (localSet A B)) ∧ many A B := by
  constructor
  · rintro ⟨x,y,z,u,v,w,a,b,c⟩
    have k := usesEdit a
    refine ⟨(read site d).mp k,?_⟩
    rcases d k with h|h
    · exact ⟨x,y,z,u,v,w,localChange h _ a,localChange h _ b,localChange h _ c⟩
    · exact h.2
  · rintro ⟨h,k⟩
    exact lift site ((read site d).mpr h) k

-- Before a third promotion the entire table is a local union.
theorem table (site : Site A B E) (d : dichotomy A B E)
    (few : ¬triple A E) (f : Edge V) :
    kept (put A E) f ↔ kept A f ∨
      (facets B f ∧ (touch A B ∨ feasible (localSet A B))) := by
  by_cases m : many A B
  · have off : ¬(touch A B ∨ feasible (localSet A B)) :=
      fun u => few ((cap site d).mpr ⟨u,m⟩)
    constructor
    · intro k
      left
      apply Classical.byContradiction
      intro notOld
      rcases available k with a|rfl
      · exact off ((read site d).mp (usesEdit (show promoted A E f from ⟨a,notOld,k⟩)))
      · exact off ((read site d).mp k)
    · rintro (o|⟨_,u⟩)
      · exact preserve o
      · exact False.elim (off u)
  exact small site d m f

theorem classify {S : Type} (site : Site A B E)
    (plans : kept (put A E) E → Plan A B E S) :
    dichotomy A B E := fun k => prune site (plans k)

end FiveCap
