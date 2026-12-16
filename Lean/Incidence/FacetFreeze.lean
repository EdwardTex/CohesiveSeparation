import FacetGate

namespace FacetFreeze
open FacetGate
variable {X I : Type}

structure Layer (X I : Type) where
  obj : X → Prop
  count : (X → Prop) → X → I → Nat

def valid (L : Layer X I) (R : (I → Nat) → Prop) (S : X → Prop) :=
  ∀ x, S x → L.obj x ∧ R (L.count S x)

def kept (L : Layer X I) (R : (I → Nat) → Prop) (x : X) :=
  ∃ S, valid L R S ∧ S x

theorem full (L : Layer X I) (R : (I → Nat) → Prop)
    (mono : monotone R) (cut : I → Nat) (ok : R cut)
    (supported : X → Prop) (has : ∀ x, supported x → L.obj x)
    (floorBound : ∀ x, supported x → below cut (L.count supported x))
    (null : ∀ S x, ¬supported x → L.count S x = fun _ => 0)
    (x : X) (existsObj : L.obj x) :
    kept L R x ↔ supported x ∨ R (fun _ => 0) := by
  constructor
  · rintro ⟨S,v,s⟩
    by_cases h : supported x
    · exact .inl h
    · exact .inr (null S x h ▸ (v x s).2)
  rintro (h|h)
  · exact ⟨supported, fun y hy => ⟨has y hy, mono _ _ (floorBound y hy) ok⟩,h⟩
  exact ⟨L.obj, fun _ hy => ⟨hy, mono _ _ (fun _ => Nat.zero_le _) h⟩,existsObj⟩

theorem residual (L M : Layer X I) (R : (I → Nat) → Prop)
    (critical : X → Prop)
    (loseL : ∀ S, valid L R S → ∀ x, S x → ¬critical x)
    (loseM : ∀ S, valid M R S → ∀ x, S x → ¬critical x)
    (same : ∀ S, (∀ x, S x → ¬critical x) → ∀ x, S x →
      (L.obj x ↔ M.obj x) ∧ L.count S x = M.count S x)
    (x : X) : kept L R x ↔ kept M R x := by
  constructor
  · rintro ⟨S,h,hx⟩
    refine ⟨S,?_,hx⟩
    intro y hy
    obtain ⟨o,e⟩ := same _ (loseL _ h) y hy
    rw [← e, ← o]
    exact h y hy
  rintro ⟨S,h,hx⟩
  refine ⟨S,?_,hx⟩
  intro y hy
  obtain ⟨o,e⟩ := same _ (loseM _ h) y hy
  rw [e,o]
  exact h y hy

end FacetFreeze
