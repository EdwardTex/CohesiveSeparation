import Std

namespace MixedHull
variable {V : Type}

/- Mark operations store an LCA and two marks attaining it. The
   descendant query includes its argument. Work in one component. -/
structure Tree (V : Type) where
  anc : V → V → Prop
  meet : V → V → V
  refl : ∀ x, anc x x
  trans : ∀ x y z, anc x y → anc y z → anc x z
  linear : ∀ x y z, anc x z → anc y z → anc x y ∨ anc y x
  left : ∀ x y, anc (meet x y) x
  right : ∀ x y, anc (meet x y) y
  glb : ∀ x y z, anc x y → anc x z → anc x (meet y z)

variable (T : Tree V) (M : V → Prop)

structure Top (r : V) : Prop where
  below : ∀ x, M x → T.anc r x
  pair : ∃ a b, M a ∧ M b ∧ T.anc (T.meet a b) r

def hull (v : V) :=
  ∃ x y, M x ∧ M y ∧ T.anc v x ∧ T.anc (T.meet x y) v

theorem single (x : V) : Top T (fun a => a = x) x :=
  ⟨by rintro _ rfl; exact T.refl _,x,x,rfl,rfl,T.left _ _⟩

theorem pick (x a b : V) :
    T.anc (T.meet x a) (T.meet x (T.meet a b)) ∨
    T.anc (T.meet x b) (T.meet x (T.meet a b)) := by
  rcases T.linear _ _ _ (T.left x a) (T.left x b) with h|h
  · exact .inl (T.glb _ _ _ (T.left _ _)
      (T.glb _ _ _ (T.right _ _) (T.trans _ _ _ h (T.right _ _))))
  · exact .inr (T.glb _ _ _ (T.left _ _)
      (T.glb _ _ _ (T.trans _ _ _ h (T.right _ _)) (T.right _ _)))

theorem update {r : V} (h : Top T M r) (x : V) :
    Top T (fun a => a = x ∨ M a) (T.meet x r) := by
  constructor
  · rintro y (e|m)
    · subst y; exact T.left _ _
    exact T.trans _ _ _ (T.right _ _) (h.below y m)
  obtain ⟨a,b,u,v,lo⟩ := h.pair
  have l := T.glb _ _ _ (T.left x (T.meet a b))
    (T.trans _ _ _ (T.right _ _) lo)
  rcases pick T x a b with q|q
  · exact ⟨x,a,.inl rfl,.inr u,T.trans _ _ _ q l⟩
  · exact ⟨x,b,.inl rfl,.inr v,T.trans _ _ _ q l⟩

theorem query {r : V} (h : Top T M r) (z : V) :
    hull T M z ↔ T.anc r z ∧ ∃ x, M x ∧ T.anc z x := by
  constructor
  · rintro ⟨x,y,a,b,d,l⟩
    exact ⟨T.trans _ _ _ (T.glb _ _ _ (h.below x a) (h.below y b)) l,x,a,d⟩
  rintro ⟨l,x,m,d⟩
  obtain ⟨a,b,u,v,lo⟩ := h.pair
  have p := T.trans _ _ _ (T.right x (T.meet a b)) (T.trans _ _ _ lo l)
  rcases pick T x a b with q|q
  · exact ⟨x,a,m,u,d,T.trans _ _ _ q p⟩
  · exact ⟨x,b,m,v,d,T.trans _ _ _ q p⟩

-- A permanently marked root turns hull membership into subtree occupancy.
theorem anchored {r : V} (a : M r) (root : ∀ z, T.anc r z) (z : V) :
    hull T M z ↔ ∃ x, M x ∧ T.anc z x := by
  have h : Top T M r := ⟨fun x _ => root x,r,r,a,a,T.left _ _⟩
  exact (query T M h z).trans ⟨And.right,fun t => ⟨root z,t⟩⟩

-- When the mark had an old neighbour, the two middle vertices
-- of an old three-edge route already connect the edited endpoints.
theorem square {G : V → V → Prop} {x y w z : V}
    (sym : ∀ a b, G a b → G b a) (ir : ∀ a, ¬G a a)
    (miss : ¬G x y) (old : G x z) (ne : w ≠ x)
    (peer : ∀ u, G w u ↔ G x u ∨ u = y) :
    G x z ∧ G z w ∧ G w y ∧ z ≠ y ∧ z ≠ w ∧ w ≠ x ∧ y ≠ w ∧ x ≠ z := by
  have p := (peer z).mpr (.inl old)
  have q := (peer y).mpr (.inr rfl)
  exact ⟨old,sym _ _ p,q,fun e => miss (e ▸ old),fun e => ir w (e ▸ p),ne,
    fun e => ir w (e ▸ q),fun e => ir z (e ▸ old)⟩

-- No cost bound on positive continuations is needed to simulate a query.
theorem cutoff (connected reports : Prop) (cost cap : Nat)
    (ok : reports ↔ connected) (negative : ¬connected → cost ≤ cap) :
    (cost > cap ∨ cost ≤ cap ∧ reports) ↔ connected := by
  constructor
  · rintro (l|h)
    · exact Classical.byContradiction (fun n => Nat.not_lt.mpr (negative n) l)
    exact ok.mp h.2
  intro c
  exact (Nat.lt_or_ge cap cost).imp id (fun h => ⟨h,ok.mpr c⟩)

end MixedHull
