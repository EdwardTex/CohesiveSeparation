import Keyed

/- A point permutation can change tag collisions for objects it fixes.
   Only the moved receivers have to transport their keys. -/
namespace TagOrbit
open Cone DeltaFamily Keyed
variable {A I K W : Type} {G H : Graph A I K W} {f : A → A}
  {x : A} {C : SetOf A}

def keys (G : Graph A I K W) (S : SetOf A) (x : A) (i : I) (k : K) :=
  ∃ w, G.rule x i k w ∧ sub (G.dep w) S

structure Move (G : Graph A I K W) (f : A → A) : Prop where
  obj : ∀ x, G.obj x → G.obj (f x)
  same : ∀ x, f x ≠ x → ∀ i, G.asks (f x) i → G.asks x i ∧
    G.need (f x) i ≤ G.need x i ∧
    ∀ k w, G.rule x i k w → ∃ v, G.rule (f x) i k v ∧
      ∀ y, G.dep v y → ∃ z, G.dep w z ∧ f z = y

theorem close (m : Move G f) : ∀ x, live G x → live G (f x) := by
  let T : SetOf A := fun y => live G y ∨ ∃ z, live G z ∧ f z = y
  have inc : sub (live G) T := fun _ p => Or.inl p
  have one : sub (live G) (step G T) := comp greatest (mono G inc)
  have good : sub T (step G T) := by
    rintro y (p | ⟨z,p,rfl⟩)
    · exact one y p
    by_cases e : f z = z
    · rw [e]; exact one z p
    have h := greatest z p
    refine ⟨m.obj z h.1, fun i a => ?_⟩
    obtain ⟨b,le,d⟩ := m.same z e i a
    apply BlockTools.weaken le
    apply BlockTools.mono _ (h.2 i b)
    rintro k ⟨w,r,u⟩
    obtain ⟨v,s,c⟩ := d k w r
    refine ⟨v,s,fun j q => ?_⟩
    obtain ⟨l,t,g⟩ := c j q
    exact Or.inr ⟨l,u l t,g⟩
  exact fun y p => ⟨T,good,Or.inr ⟨y,p,rfl⟩⟩

theorem sameBit (m : Move G f) (inv : ∀ a, f (f a) = a) :
    live G x ↔ live G (f x) := by
  refine ⟨close m _,fun p => ?_⟩
  simpa only [inv] using close m _ p

-- H is the new system. A single new key can be reproduced, or the
-- available old keys already meet the entire demand.
structure Cover (G H : Graph A I K W) (C : SetOf A) : Prop where
  forward : ∀ S, sub (step G S) (step H S)
  obj : ∀ x, C x → H.obj x → G.obj x
  rule : ∀ x, C x → ∀ i, G.asks x i → H.asks x i ∧ G.need x i ≤ H.need x i ∧
    ∀ k w, H.rule x i k w → sub (H.dep w) (live H) →
      keys G (fun y => C y ∧ live H y) x i k ∨
      Many (G.need x i) (keys G (fun y => C y ∧ live H y) x i)

theorem freeze (c : Cover G H C) (p : C x) : live G x ↔ live H x := by
  constructor
  · exact fun ⟨S,g,h⟩ => ⟨S,comp g (c.forward S),h⟩
  intro u
  let S : SetOf A := fun y => C y ∧ live H y
  refine ⟨S,?_,p,u⟩
  rintro y ⟨a,b⟩
  have h := greatest y b
  refine ⟨c.obj _ a h.1,fun i v => ?_⟩
  obtain ⟨ask,le,test⟩ := c.rule y a i v
  by_cases yes : Many (G.need y i) (keys G S y i)
  · exact yes
  apply BlockTools.weaken le
  apply BlockTools.mono _ (h.2 i ask)
  rintro k ⟨w,r,d⟩
  exact (test k w r d).resolve_right yes

theorem lookup (c : Cover G H C) (m : Move H f) (inv : ∀ a, f (f a) = a)
    (q : C (f x)) : live H x ↔ live G (f x) :=
  (sameBit m inv).trans (freeze c q).symm

-- Adding a fixed multiset to distinct extension labels is injective.
theorem inject {P T : Type} {R : P → Prop} {k : Nat} (g : P → T)
    (inj : ∀ u v, g u = g v → u = v) (h : Many k R) :
    Many k (fun t => ∃ a, R a ∧ g a = t) :=
  BlockTools.push g inj (fun a p => ⟨a,p,rfl⟩) h

end TagOrbit
