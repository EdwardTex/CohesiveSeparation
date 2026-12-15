import Keyed

namespace Keyed
open DeltaFamily
variable {A I K W : Type}

/-- Equality on surviving identifiers for arbitrary edits. The exterior can
    include both fresh objects and identifiers that have ceased to exist. -/
theorem unchanged (G H : Graph A I K W) (B : SetOf A) :
    (∀ x, B x → (live G x ↔ live H x)) ↔
    let P := fun x => B x ∧ live G x
    valid H B P ∧ ∀ T, valid H B T → sub P T → sub T P := by
  dsimp
  constructor
  · intro e
    have eq : (fun x => B x ∧ live G x) = (fun x => B x ∧ live H x) :=
      funext fun x => propext ⟨fun h => ⟨h.1,(e _ h.1).mp h.2⟩,
        fun h => ⟨h.1,(e _ h.1).mpr h.2⟩⟩
    rw [eq]
    exact ⟨(recover H B).1,fun _ v _ x h => ⟨v.1 _ h,pins v x h⟩⟩
  rintro ⟨p,n⟩ x b
  exact ⟨fun h => pins p x ⟨b,h⟩,fun h =>
    (n _ (recover H B).1 (fun y t => ⟨t.1,pins p y t⟩) x ⟨b,h⟩).2⟩
end Keyed

namespace Exchange
open Incidence DeltaFamily Cone
variable {A W : Type} {G H : Graph A W} {z : A} {k r : Nat}

/-- Witness identifiers use one common incidence relation in both snapshots. -/
structure Edit (G H : Graph A W) (z : A) : Prop where
  objects : G.obj = H.obj
  edges : G.edge = H.edge
  localize : ∀ w, ¬G.edge z w → (G.wit w ↔ H.wit w)

def cap (G : Graph A W) (z : A) (r : Nat) :=
  ¬Many (r+1) (fun w => G.wit w ∧ G.edge z w)

theorem rev (e : Edit G H z) : Edit H G z :=
  ⟨e.objects.symm,e.edges.symm,fun w n => (e.localize w (by rwa [e.edges])).symm⟩

theorem lower (l : k ≤ r) : sub (live G r) (live G k) :=
  fun _ h => ⟨live G r,fun _ m =>
    ⟨(greatest _ m).1,BlockTools.weaken l (greatest _ m).2⟩,h⟩

theorem below (c : cap G z r) (l : r < k) : ¬live G k z :=
  fun h => c (BlockTools.weaken l (BlockTools.mono
    (fun _ u => ⟨u.1,u.2.1⟩) (greatest z h).2))

theorem tight {S : SetOf A} (h : good G r S) (m : S z) (c : cap G z r)
    {w : W} (a : G.wit w) (b : G.edge z w) : ∀ x, G.edge x w → S x := by
  have u : usable G S z w := by
    apply Classical.byContradiction
    intro n
    apply c
    apply BlockTools.mono _ (BlockTools.addOne _ (h z m).2 n)
    rintro t (p|p)
    · exact p.symm ▸ And.intro a b
    exact ⟨p.1,p.2.1⟩
  exact u.2.2

/-- A lost witness used in G touches only objects already supported in H. -/
theorem carry (e : Edit G H z)
    (safe : ∀ w, usable G (live G k) z w → ∀ a, G.edge a w → live H k a) :
    sub (live G k) (live H k) := by
  let S := fun x => live G k x ∨ live H k x
  have right (a) (p : live H k a) : H.obj a ∧ Many k (usable H S a) :=
    ⟨(greatest a p).1,BlockTools.mono
      (fun _ u => ⟨u.1,u.2.1,fun _ t => .inr (u.2.2 _ t)⟩) (greatest a p).2⟩
  intro x m
  refine ⟨S,?_,.inl m⟩
  rintro a (p|p)
  · by_cases t : live H k a
    · exact right _ t
    refine ⟨e.objects ▸ (greatest a p).1,BlockTools.mono ?_ (greatest a p).2⟩
    intro w u
    have n : ¬G.edge z w := fun b => t (safe w ⟨u.1,b,u.2.2⟩ _ u.2.1)
    exact ⟨(e.localize w n).mp u.1,by rw [← e.edges]; exact u.2.1,
      fun y d => .inl (u.2.2 _ (by rwa [e.edges]))⟩
  exact right _ p

theorem cutoff (e : Edit G H z) (n : ¬live H k z) :
    live G k = live H k ↔ ¬live G k z := by
  refine ⟨fun h => by rwa [h],fun m => antisym (carry e ?_) (carry (rev e) ?_)⟩
  · exact fun _ u => (m (u.2.2 _ u.2.1)).elim
  exact fun _ u => (n (u.2.2 _ u.2.1)).elim

/-- One support check on the old r-layer decides equality at every level. -/
theorem saturated (e : Edit G H z) (a : cap G z r) (b : cap H z r)
    (m : live G r z) :
    (∀ k, live G k = live H k) ↔ good H r (live G r) := by
  refine ⟨fun h => by rw [h r]; exact greatest,fun h k => ?_⟩
  by_cases l : k ≤ r
  · apply antisym (carry e _) (carry (rev e) _)
    · intro w u x t
      exact lower l _ ⟨_,h,tight greatest m a u.1 u.2.1 x t⟩
    intro w u x t
    exact lower l _ (tight h m b u.1 u.2.1 x t)
  exact (cutoff e (below b (Nat.lt_of_not_ge l))).mpr (below a (Nat.lt_of_not_ge l))

theorem eitherSide (e : Edit G H z) (a : cap G z r) (b : cap H z r)
    (m : live G r z ∨ live H r z) :
    (∀ k, live G k = live H k) ↔ live G r z ∧ good H r (live G r) := by
  constructor
  · intro h
    exact ⟨m.elim id (fun p => by rwa [h r]),by rw [h r]; exact greatest⟩
  exact fun h => (saturated e a b h.1).mpr h.2

/-- When all old partners can survive without the pivot, testing the
    new partners in the old table is necessary and sufficient. -/
theorem partners (e : Edit G H z) (a : cap G z r) (b : cap H z r)
    (m : live G r z) (raw : Many r (fun w => H.wit w ∧ H.edge z w))
    (strip : good H r (fun x => live G r x ∧ x ≠ z)) :
    (∀ k, live G k = live H k) ↔
    ∀ w, H.wit w → H.edge z w → ∀ x, H.edge x w → live G r x := by
  rw [saturated e a b m]
  refine ⟨fun h _ u v => tight h m b u v,?_⟩
  intro p x t
  refine ⟨e.objects ▸ (greatest _ t).1,?_⟩
  by_cases d : x = z
  · subst x
    exact BlockTools.mono (fun w u => ⟨u.1,u.2,p w u.1 u.2⟩) raw
  exact BlockTools.mono (fun _ u => ⟨u.1,u.2.1,fun _ v => (u.2.2 _ v).1⟩)
    (strip x ⟨t,d⟩).2
end Exchange
