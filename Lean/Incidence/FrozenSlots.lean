import FrozenOrder

/- Positions may be kept physically or addressed by their current name.
   Records here are ordered tuples, with repeated coordinates forbidden
   in the intended application. -/
namespace FrozenSlots
open FrozenOrder FaceSlice
variable {I V : Type} {G H K : (I → V) → Prop} {f g : V → V}

def mixed (G H : (I → V) → Prop) (f : V → V) :=
  ∀ a b : I → V, G a → (∀ i, b i = a i ∨ f (b i) = a i) → H b

structure Trace (G H : (I → V) → Prop) (f : V → V) : Prop where
  pull : ∀ a, H a ↔ G (f ∘ a)
  mix : mixed G H f

theorem step (insert : ∀ a, G a → H a) (pull : ∀ a, H a ↔ G (f ∘ a))
    (idem : ∀ x, f (f x) = f x) : Trace G H f := by
  refine ⟨pull, ?_⟩
  intro a b ha h
  have e : f ∘ b = f ∘ a := by
    funext i
    change f (b i) = f (a i)
    rcases h i with eq | eq
    · rw [eq]
    · rw [← eq, idem]
  exact (pull b).mpr (e.symm ▸ (pull a).mp (insert a ha))

theorem compose (t : Trace G H f) (s : Trace H K g) :
    Trace G K (f ∘ g) := by
  classical
  refine ⟨fun a => (s.pull a).trans (t.pull _), ?_⟩
  intro a b ha q
  let c := fun i => if b i = a i then a i else g (b i)
  apply s.mix c b
  · apply t.mix a c ha
    intro i
    by_cases e : b i = a i
    · exact Or.inl (if_pos e)
    · exact Or.inr ((congrArg f (if_neg e : c i = _)).trans ((q i).resolve_left e))
  · intro i
    by_cases e : b i = a i
    · exact Or.inl (e.trans (if_pos e).symm)
    · exact Or.inr (if_neg e).symm

-- Original positions on the same true record cannot acquire one
-- another's names. Keeping position i and replacing j would collide.
theorem separate (t : Trace G H f)
    (simple : ∀ a, H a → ∀ i j, i ≠ j → a i ≠ a j)
    {a : I → V} (ha : G a) {i j : I} (ne : i ≠ j) : f (a i) ≠ a j := by
  classical
  intro e
  let b := fun k => if k = j then a i else a k
  have h : H b := by
    apply t.mix a b ha
    intro k
    by_cases u : k = j
    · subst k
      exact Or.inr ((congrArg f (if_pos rfl : b j = _)).trans e)
    · exact Or.inl (if_neg u)
  exact simple b h i j ne ((if_neg ne : b i = _).trans (if_pos rfl : b j = _).symm)

-- If exactly one tuple was repaired, every other demand of the
-- copied star was already met.
theorem previous {A : Type} {old new : A → Prop} {hole : A}
    (one : ∀ a b, new a → ¬old a → new b → ¬old b → a = b)
    (fixed : new hole) (gap : ¬old hole) {a : A} (ha : new a) (ne : a ≠ hole) :
    old a :=
  Classical.byContradiction fun no => ne (one a hole ha no fixed gap)

-- A p-face using a spare, or both special positions, misses an
-- anchor. After dropping it at least two doubled positions remain.
theorem capacity {p anchors special spares : Nat}
    (fit : anchors + special + spares ≤ p)
    (trigger : 0 < spares ∨ 2 ≤ special)
    (conflict : 0 < spares → anchors < p - 1)
    (two : special ≤ 2) :
    anchors < p - 1 ∧ 2 ≤ p + 2 - (special + spares) := by
  omega

theorem surplus {m i : Nat} (big : 3 ≤ m) (small : 2*i ≤ m) (pos : 0 < i) :
    bin m i < bin (m-1) i + 2 * bin (m-1) (i-1) ∧
    bin m i < square (m-3) i := by
  refine ⟨?_, scan small big pos⟩
  cases m with
  | zero => omega
  | succ m =>
    cases i with
    | zero => omega
    | succ k => exact triple (by omega)

end FrozenSlots
