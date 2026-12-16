import FacetFreeze

namespace RelayFreeze
open FacetGate FacetFreeze
variable {X I : Type}

-- Counts can increase only on protected objects and only if the pivot survives.
structure Cut (A B : Layer X I) (T : I → Nat) (zone leaf : X → Prop)
    (pivot : X) : Prop where
  same : ∀ x, A.obj x ↔ B.obj x
  inc : ∀ S x, below (A.count S x) (B.count S x)
  grow : ∀ (S U : X → Prop), (∀ x, S x → U x) → ∀ x, below (A.count S x) (A.count U x)
  old : ∀ x, zone x → A.obj x ∧ below T (A.count zone x)
  outer : ∀ S x, ¬zone x → B.count S x = A.count S x
  low : ∀ (S : X → Prop), (∀ x, S x → B.obj x) → ∀ x, leaf x → below (B.count S x) T
  last : ∀ (S : X → Prop), (∀ x, S x → B.obj x) → (∀ x, S x → ¬leaf x) →
    below (B.count S pivot) T
  stop : ∀ (S : X → Prop), ¬S pivot → ∀ x, B.count S x = A.count S x

variable {A B : Layer X I} {T : I → Nat} {zone leaf : X → Prop}
  {p : X} {R : (I → Nat) → Prop}

theorem blocked (c : Cut A B T zone leaf p) (m : monotone R)
    (no : ¬R T) {S : X → Prop} (v : valid B R S) : ¬S p := by
  have sub : ∀ x, S x → B.obj x := fun x h => (v x h).1
  have l : ∀ x, S x → ¬leaf x :=
    fun x u a => no (m _ _ (c.low S sub x a) (v x u).2)
  exact fun hp => no (m _ _ (c.last S sub l) (v p hp).2)

theorem unchanged (c : Cut A B T zone leaf p) (m : monotone R)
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

end RelayFreeze
