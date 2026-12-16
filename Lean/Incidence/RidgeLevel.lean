import FrozenSpectrum
import RidgeRead

namespace RidgeLevel
open FrozenSpectrum DeltaFamily
variable {A I : Type} {G H : System A I} {P : Profile I → Prop}
  {B : SetOf A} {cap : Profile I} {x : A}

-- If a whole region is anchored at the profile, the remaining objects
-- may have smaller scores. The test on these objects still agrees.
theorem transfer (up : increasing P)
    (old : ∀ a, B a → (live G P a ↔ P cap))
    (new : ∀ a, B a → (live H P a ↔ P cap))
    (same : ∀ S, (∀ a, B a → (S a ↔ P cap)) →
      ∀ a, S a → ¬ B a → (G.obj a ↔ H.obj a) ∧ G.score S a = H.score S a)
    (h : live G P x) : live H P x := by
  let U := union (live G P) (live H P)
  have fixed : ∀ a, B a → (U a ↔ P cap) := by
    intro a b
    exact ⟨fun f => f.elim (old a b).mp (new a b).mp,
      fun f => .inr ((new a b).mpr f)⟩
  refine ⟨U,?_,.inl h⟩
  intro a m
  have ext : live H P a → H.obj a ∧ P (H.score U a) := by
    intro l
    have g := greatest up a l
    exact ⟨g.1,up _ _ (H.up _ U (fun _ t => .inr t) a) g.2⟩
  by_cases b : B a
  · exact ext ((new a b).mpr ((fixed a b).mp m))
  rcases m with t|t
  · obtain ⟨e,r⟩ := same U fixed a (.inl t) b
    have g := greatest up a t
    exact ⟨e.mp g.1,r ▸ up _ _ (G.up _ U (fun _ q => .inl q) a) g.2⟩
  exact ext t

-- The new record in a unique facet attains every coordinate of its
-- raw profile on the ranks of that very facet.
theorem record (up : increasing P)
    (raw : below (G.score G.obj x) cap) {block : SetOf A} (m : block x)
    (pack : ∀ a, block a → G.obj a ∧ below cap (G.score block a)) :
    live G P x ↔ P cap := by
  refine ⟨?_,lower up m pack⟩
  intro h
  have l := greatest up x h
  exact up _ _ (fun i => Nat.le_trans
    (G.up (live G P) G.obj (fun y t => (greatest up y t).1) x i) (raw i)) l.2

-- One unit of support is enough to pin the other records of a
-- newly completed simplex, whatever their higher layer numbers.
theorem safe (up : increasing P) {e : A} (fresh : ¬ G.obj e)
    (old : ∀ a, H.obj a → a ≠ e → G.obj a)
    (stable : ∀ S, ¬S e → ∀ a, S a → H.obj a →
      H.score S a = G.score S a)
    (raw : ∀ S, sub S H.obj → below (H.score S e) cap)
    (hit : ∀ S, sub S H.obj → S e → ∀ a, S a → a ≠ e →
      H.score S a ≠ H.score (drop S e) a → P cap → live G P a)
    (orig : G.obj x) (after : live H P x) : live G P x := by
  let S := live H P
  have hs : good H P S := greatest up
  have sh : sub S H.obj := fun a t => (hs a t).1
  let U := union (live G P) (drop S e)
  refine ⟨U,?_,.inr ⟨after,fun t => fresh (t ▸ orig)⟩⟩
  intro a h
  have yes : live G P a → G.obj a ∧ P (G.score U a) := by
    intro m
    have g := greatest up a m
    exact ⟨g.1,up _ _ (G.up _ U (fun _ t => .inl t) a) g.2⟩
  rcases h with m|⟨m,ne⟩
  · exact yes m
  by_cases eq : H.score S a = H.score (drop S e) a
  · have same := stable (drop S e) (fun t => t.2 rfl) a ⟨m,ne⟩ (sh a m)
    refine ⟨old a (sh a m) ne,up _ _ (G.up (drop S e) U (fun _ t => .inr t) a) ?_⟩
    rw [← same,← eq]
    exact (hs a m).2
  have he : S e := Classical.byContradiction fun n =>
    eq (congrArg (fun T => H.score T a) (antisym
      (fun z t => ⟨t,fun p => n (p ▸ t)⟩) (fun _ h => h.1)))
  exact yes (hit S sh he a m ne eq (up _ _ (raw S sh) (hs e he).2))

end RidgeLevel
