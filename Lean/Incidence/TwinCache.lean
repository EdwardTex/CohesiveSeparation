import Incidence

/- Existential patterns on positive facts, including the two colours
   "present and live" and "present and dead". A pattern may identify
   variables. A silent step is an expanding idempotent pullback. -/
namespace TwinCache
open DeltaFamily
variable {V A X J : Type}

structure Copy (S T : SetOf A) (f : V → V) (g : A → A) : Prop where
  keep : sub S T
  pull : ∀ a, T a ↔ S (g a)
  idem : ∀ v, f (f v) = f v

/-- Multiple distinguished variables can be held at once. -/
theorem anchored {S T : SetOf A} {f : V → V} {g : A → A}
    (c : Copy S T f g) {P : (X → V) → J → A}
    (map : ∀ e j, P (f ∘ e) j = g (P e j)) (D : SetOf X) (a : X → V) :
    (∃ e : X → V, (∀ x, D x → e x = a x) ∧ ∀ j, T (P e j)) ↔
    (∃ e : X → V, (∀ x, D x → e x = f (a x)) ∧ ∀ j, S (P e j)) := by
  classical
  constructor
  · rintro ⟨e,h,p⟩
    refine ⟨f ∘ e,fun x d => congrArg f (h x d),fun j => ?_⟩
    rw [map]
    exact (c.pull _).mp (p j)
  rintro ⟨e,h,p⟩
  let u := fun x => if D x then a x else e x
  have fixed : ∀ x, D x → f (f (a x)) = f (a x) := by
    intro x d
    exact c.idem _
  have eq : f ∘ u = f ∘ e := by
    funext x
    by_cases d : D x
    · simp [u,d,h x d,fixed x d]
    simp [u,d]
  refine ⟨u,fun x d => if_pos d,fun j => (c.pull _).mpr ?_⟩
  rw [← map,eq,map]
  exact (c.pull _).mp (c.keep _ (p j))

/-- A query table indexed by anchors is stored once. A new update
    precomposes only the map from vertices to their original names. -/
theorem advance {S T : SetOf A} {f : V → V} {g : A → A}
    (c : Copy S T f g) {P : (X → V) → J → A}
    (map : ∀ e j, P (f ∘ e) j = g (P e j))
    (D : SetOf X) (rep : V → V) (table : (X → V) → Prop)
    (ok : ∀ a : X → V, table (rep ∘ a) ↔
      ∃ e : X → V, (∀ x, D x → e x = a x) ∧ ∀ j, S (P e j)) (a : X → V) :
    table ((rep ∘ f) ∘ a) ↔
      ∃ e : X → V, (∀ x, D x → e x = a x) ∧ ∀ j, T (P e j) :=
  (ok (f ∘ a)).trans (anchored c map D a).symm

/-- A single-point copy only writes one entry of the map. -/
theorem update (rep f : V → V) (x y : V) (move : f x = y)
    (rest : ∀ z, z ≠ x → f z = z) :
    (rep ∘ f) x = rep y ∧ ∀ z, z ≠ x → (rep ∘ f) z = rep z :=
  ⟨congrArg rep move,fun z n => congrArg rep (rest z n)⟩

end TwinCache
