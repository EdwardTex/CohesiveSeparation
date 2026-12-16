import FrozenSpectrum

namespace CoupleIce
open DeltaFamily FrozenSpectrum
variable {A I : Type} {G H : System A I} {P : Profile I → Prop}
    {left right : SetOf A} {cap : Profile I}

-- Fixed left-hand objects attain the cap without any probe.
-- Each right-hand object is bounded by the cap even with every witness.
-- Only a left object can receive a witness through a later probe.
structure Guard (G H : System A I) (left right : SetOf A) (cap : Profile I) : Prop where
  forward : sub G.obj H.obj
  lift : ∀ S, sub S G.obj → ∀ x, S x → below (G.score S x) (H.score S x)
  blocks : ∀ x, G.obj x → left x → ∃ S, S x ∧ sub S G.obj ∧
    ∀ y, S y → below cap (G.score S y)
  small : ∀ x, right x → below (H.score H.obj x) cap
  localOnly : ∀ S, sub S H.obj → ∀ x, S x → G.obj x →
    (left x → ∀ y, right y → ¬S y) →
    below (H.score S x) (G.score (fun y => S y ∧ G.obj y) x)

theorem freeze (c : Guard G H left right cap) (up : increasing P)
    {x : A} (old : G.obj x) : live G P x ↔ live H P x := by
  constructor
  · rintro ⟨S,h,a⟩
    have s : sub S G.obj := fun y m => (h y m).1
    exact ⟨S,fun y m => ⟨c.forward _ (s _ m),up _ _ (c.lift S s y m) (h y m).2⟩,a⟩
  rintro ⟨S,h,a⟩
  have s : sub S H.obj := fun y m => (h y m).1
  let T := fun y => S y ∧ G.obj y
  -- Old hot objects can be added even if they were outside S.
  let U := fun y => T y ∨ live G P y
  have t : sub T U := fun _ m => .inl m
  have l : sub (live G P) U := fun _ m => .inr m
  refine ⟨U,?_,.inl ⟨a,old⟩⟩
  rintro y (⟨m,o⟩|m)
  · refine ⟨o,?_⟩
    by_cases k : left y ∧ ∃ z, right z ∧ S z
    · obtain ⟨b,z,r,d⟩ := k
      have yes := up _ _ (fun i => Nat.le_trans (H.up S _ s z i) (c.small z r i)) (h z d).2
      obtain ⟨B,e,w,q⟩ := c.blocks y o b
      have alive : live G P y := lower up e (fun v j => ⟨w _ j,q _ j⟩) yes
      exact up _ _ (G.up _ _ l y) (greatest up y alive).2
    have cut := c.localOnly S s y m o (fun b z r g => k ⟨b,z,r,g⟩)
    exact up _ _ (fun i => Nat.le_trans (cut i) (G.up _ _ t y i)) (h y m).2
  exact ⟨(greatest up y m).1,up _ _ (G.up _ _ l y) (greatest up y m).2⟩

end CoupleIce
