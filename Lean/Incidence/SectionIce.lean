import FrozenSpectrum

namespace SectionIce
open FrozenSpectrum DeltaFamily
variable {A I : Type} {G H : System A I} {P : Profile I → Prop}
    {base : Profile I} {block guard : SetOf A} {x : A}

-- In one direction all static faces are protected. In the other
-- direction, the private points can be removed before public ones.
theorem barrier (up : increasing P) (a : block x)
    (member : ∀ y, block y → G.obj y)
    (core : ∀ y, block y → below base (G.score block y))
    (first : ∀ y, guard y → below (G.score G.obj y) base)
    (after : ∀ T, sub T G.obj → (∀ y, guard y → ¬T y) → below (G.score T x) base) :
    live G P x ↔ P base := by
  constructor
  · rintro ⟨T,h,t⟩
    have s : sub T G.obj := fun y m => (h y m).1
    by_cases e : ∃ y, guard y ∧ T y
    · obtain ⟨y,g,m⟩ := e
      exact up _ _ (fun i => Nat.le_trans (G.up _ _ s y i) (first y g i)) (h y m).2
    exact up _ _ (after T s (fun y g m => e ⟨y,g,m⟩)) (h x t).2
  exact lower up a (fun y m => ⟨member y m,core y m⟩)

-- The first edited record can rely on all of its original sides.
-- A new support involving the second edit forces that edit to survive.
theorem first (up : increasing P) (a : block x)
    (ok : ∀ y, block y → G.obj y ∧ below base (G.score block y))
    (after : ∀ y, block y → H.obj y ∧ below base (H.score block y))
    (raw : below (G.score G.obj x) base)
    {z : A} (weak : below (H.score H.obj z) base)
    (without : ∀ T, sub T H.obj → ¬T z → below (H.score T x) base) :
    live G P x ↔ live H P x := by
  constructor
  · intro m
    exact lower up a after
      (up _ _ (fun i => Nat.le_trans
        (G.up _ G.obj (fun y t => (greatest up y t).1) x i) (raw i)) (greatest up x m).2)
  intro m
  apply lower up a ok
  by_cases h : live H P z
  · exact up _ _ (fun i => Nat.le_trans
      (H.up _ H.obj (fun y t => (greatest up y t).1) z i) (weak i)) (greatest up z h).2
  exact up _ _ (without _ (fun y t => (greatest up y t).1) h) (greatest up x m).2

end SectionIce
