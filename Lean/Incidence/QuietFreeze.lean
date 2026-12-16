import FacetFreeze

namespace QuietFreeze
open FacetGate FacetFreeze
variable {X I : Type}

-- The cover need not include all old objects. The upper bound may
-- require several rounds before a subface of the edit disappears.
structure Peel (A B : Layer X I) (T : I → Nat) (zone : X → Prop)
    (death : X → Nat) (pivot : X) : Prop where
  same : ∀ x, A.obj x ↔ B.obj x
  inc : ∀ S x, below (A.count S x) (B.count S x)
  grow : ∀ (S U : X → Prop), (∀ x, S x → U x) →
    ∀ x, below (A.count S x) (A.count U x)
  old : ∀ x, zone x → A.obj x ∧ below T (A.count zone x)
  outer : ∀ S x, ¬zone x → B.count S x = A.count S x
  limit : ∀ x, death x ≤ death pivot → ∀ (S : X → Prop),
    (∀ y, S y → B.obj y ∧ death x ≤ death y) → below (B.count S x) T
  stop : ∀ (S : X → Prop), ¬S pivot → ∀ x, B.count S x = A.count S x

variable {A B : Layer X I} {T : I → Nat} {zone : X → Prop}
  {death : X → Nat} {p : X} {R : (I → Nat) → Prop}

theorem blocked (c : Peel A B T zone death p) (m : monotone R)
    (no : ¬R T) {S : X → Prop} (v : valid B R S) : ¬S p := by
  have aux : ∀ n, n ≤ death p → ∀ y, S y → n < death y := by
    intro n
    induction n with
    | zero =>
      intro b y h
      apply Classical.byContradiction
      intro u
      exact no (m _ _ (c.limit y (by omega) S
        (fun i k => ⟨(v i k).1,by omega⟩)) (v y h).2)
    | succ n ih =>
      intro b y h
      apply Classical.byContradiction
      intro u
      have lo := ih (by omega)
      exact no (m _ _ (c.limit y (by omega) S
        (fun i k => ⟨(v i k).1,by have := lo i k; omega⟩)) (v y h).2)
  exact fun h => Nat.lt_irrefl _ (aux _ (Nat.le_refl _) p h)


theorem unchanged (c : Peel A B T zone death p) (m : monotone R)
    (x : X) : kept B R x ↔ kept A R x := by
  constructor
  · rintro ⟨S,v,h⟩
    by_cases ok : R T
    · let U := fun y => S y ∨ zone y
      refine ⟨U,?_,.inl h⟩
      intro y a
      by_cases z : zone y
      · exact ⟨(c.old y z).1, m _ _ (c.grow zone U (fun _ b => .inr b) y)
          (m _ _ (c.old y z).2 ok)⟩
      · obtain ⟨o,r⟩ := v y (a.resolve_right z)
        rw [c.outer S y z] at r
        exact ⟨(c.same y).mpr o,m _ _ (c.grow S U (fun _ b => .inl b) y) r⟩
    · exact ⟨S,fun y a => ⟨(c.same y).mpr (v y a).1,
        c.stop S (blocked c m ok v) y ▸ (v y a).2⟩,h⟩
  · rintro ⟨S,v,h⟩
    exact ⟨S,fun y a => ⟨(c.same y).mp (v y a).1,m _ _ (c.inc S y) (v y a).2⟩,h⟩

end QuietFreeze
