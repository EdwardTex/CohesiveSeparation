import FrozenSpectrum

namespace ForkCone
open DeltaFamily FrozenSpectrum

variable {A B I : Type} {G : System A I} {H : System B I}
    {e : A → B} {belowA : B → A → Prop} {shift : Profile I → Profile I}

def lift (e : A → B) (belowA : B → A → Prop) (S : SetOf A) : SetOf B :=
  fun y => ∃ x, S x ∧ (e x = y ∨ belowA y x)

-- An ordinary r-face and the copies obtained by swapping one point
-- with the new apex. For the copies the swap gives only a lower bound.
structure Cert (G : System A I) (H : System B I) (e : A → B)
    (belowA : B → A → Prop) (shift : Profile I → Profile I) : Prop where
  old : ∀ x, H.obj (e x) → G.obj x
  mono : ∀ u v, below u v → below (shift u) (shift v)
  down : ∀ T, sub T H.obj → ∀ x, T (e x) →
    below (H.score T (e x)) (shift (G.score (T ∘ e) x))
  up : ∀ S, sub S G.obj → ∀ x, S x → ∀ y, e x = y ∨ belowA y x →
    H.obj y ∧ below (shift (G.score S x)) (H.score (lift e belowA S) y)
  witness : ∀ T, sub T H.obj → ∀ y, T y → H.score T y ≠ (fun _ => 0) →
    (∃ x, e x = y) ∨ ∃ x, T (e x) ∧ belowA y x

variable {P : Profile I → Prop} (c : Cert G H e belowA shift) (mono : increasing P)
include c mono

theorem project (x : A) :
    live H P (e x) ↔ live G (P ∘ shift) x := by
  constructor
  · rintro ⟨T,h,m⟩
    refine ⟨T ∘ e,?_,m⟩
    exact fun a g => ⟨c.old a (h _ g).1,
      mono _ _ (c.down T (fun y f => (h y f).1) a g) (h _ g).2⟩
  rintro ⟨S,h,m⟩
  refine ⟨lift e belowA S,?_,x,m,.inl rfl⟩
  rintro y ⟨a,g,b⟩
  have v := c.up S (fun w t => (h w t).1) a g y b
  exact ⟨v.1,mono _ _ v.2 (h a g).2⟩

theorem apex (y : B) (obj : H.obj y) (fresh : ¬∃ x, e x = y) :
    live H P y ↔ P (fun _ => 0) ∨ ∃ x, live G (P ∘ shift) x ∧ belowA y x := by
  constructor
  · intro yes
    have ok := greatest mono (G:=H)
    by_cases z : H.score (live H P) y = (fun _ => 0)
    · exact .inl (z ▸ (ok y yes).2)
    obtain ⟨x,g,t⟩ := (c.witness _ (fun a m => (ok a m).1) y yes z).resolve_left fresh
    exact .inr ⟨x,(project c mono x).mp g,t⟩
  rintro (zero|⟨x,⟨S,h,m⟩,d⟩)
  · exact ⟨H.obj,fun a l => ⟨l,mono _ _ (fun i => Nat.zero_le _) zero⟩,obj⟩
  refine ⟨lift e belowA S,?_,x,m,.inr d⟩
  rintro z ⟨a,g,b⟩
  have v := c.up S (fun w t => (h w t).1) a g z b
  exact ⟨v.1,mono _ _ v.2 (h a g).2⟩

end ForkCone
