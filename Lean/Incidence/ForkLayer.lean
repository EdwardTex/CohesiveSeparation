import FrozenSpectrum

namespace ForkLayer
open FrozenSpectrum DeltaFamily
variable {A I : Type} {G : System A I} {P : Profile I → Prop}
    {cut : Profile I} {x guard : A} {side : SetOf A}

-- A permanently unmatched object in each shore pays for the only
-- extra extension of any hit object in that shore.
theorem triangle (up : increasing P) (a : side x)
    (member : ∀ y, side y → G.obj y)
    (block : ∀ y, side y → ∀ i, G.score side y i ≥ cut i)
    (low : below (G.score G.obj guard) cut)
    (rest : ∀ T, sub T G.obj → ¬T guard → below (G.score T x) cut) :
    live G P x ↔ P cut := by
  constructor
  · rintro ⟨T,h,l⟩
    have s : sub T G.obj := fun y m => (h y m).1
    by_cases keep : T guard
    · exact up _ _ (fun i => Nat.le_trans (G.up T G.obj s guard i) (low i)) (h _ keep).2
    exact up _ _ (rest T s keep) (h x l).2
  exact lower up a (fun y m => ⟨member y m,block y m⟩)

-- After removing the probes the old writes read their original vector.
theorem write (up : increasing P) {probe : SetOf A}
    (root : side x)
    (core : ∀ y, side y → G.obj y ∧ below cut (G.score side y))
    (small : ∀ y, probe y → below (G.score G.obj y) cut)
    (residual : ∀ T, sub T G.obj → (∀ y, T y → ¬probe y) → below (G.score T x) cut) :
    live G P x ↔ P cut := by
  constructor
  · rintro ⟨T,h,l⟩
    have s : sub T G.obj := fun y m => (h y m).1
    by_cases any : ∃ y, T y ∧ probe y
    · obtain ⟨y,m,t⟩ := any
      exact up _ _ (fun i => Nat.le_trans (G.up _ _ s y i) (small y t i)) (h y m).2
    exact up _ _ (residual T s (fun y m n => any ⟨y,m,n⟩)) (h x l).2
  exact lower up root core

end ForkLayer
