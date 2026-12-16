import CloneCone

/- Each base edge has a role. Its opposite demand is permanently
   supplied. Spokes count the edge's role at both ends. -/
namespace RoleCone
open Cone
variable {V I U : Type} {R : V → V → I → Prop} {b : I → Nat}
  {A P : U → V → Prop} {Q : V → V → I → Prop} {v z : V}

def dense (R : V → V → I → Prop) (b : I → Nat) (D S : V → Prop) :=
  ∀ x, S x → D x ∧ ∀ i, Many (b i) (fun y => R x y i ∧ S y)

def core (R : V → V → I → Prop) (b : I → Nat) (D : V → Prop) (x : V) :=
  ∃ S, dense R b D S ∧ S x

structure Valid (R : V → V → I → Prop) (b : I → Nat)
    (A P : U → V → Prop) (Q : V → V → I → Prop) : Prop where
  base : ∀ x y i, Q x y i → R x y i ∧ Many (b i) (fun u => P u x ∧ P u y)
  star : ∀ u x, P u x → A u x ∧ ∀ i, Many (b i) (fun y => Q x y i ∧ P u y)

def spoke (R : V → V → I → Prop) (b : I → Nat) (A : U → V → Prop) (u : U) (v : V) :=
  ∃ P Q, Valid R b A P Q ∧ P u v

theorem restrict (h : Valid R b A P Q) (u : U) :
    dense R b (A u) (P u) := by
  intro x m
  have p := h.star _ _ m
  exact ⟨p.1,fun i => BlockTools.mono (fun y t => ⟨(h.base x y i t.1).1,t.2⟩) (p.2 i)⟩

theorem expand {D : V → Prop} (many : ∀ i, Many (b i) (fun u => ∀ x, D x → A u x))
    {u : U} (ok : ∀ x, D x → A u x) (c : core R b D v) : spoke R b A u v := by
  obtain ⟨S,h,s⟩ := c
  let L := fun w x => (∀ y, D y → A w y) ∧ S x
  let T := fun x y i => S x ∧ S y ∧ R x y i
  refine ⟨L,T,⟨?_,?_⟩,ok,s⟩
  · rintro x y i ⟨p,q,r⟩
    exact ⟨r,BlockTools.mono (fun _ m => ⟨⟨m,p⟩,m,q⟩) (many i)⟩
  · rintro a x ⟨m,p⟩
    exact ⟨m x (h x p).1,fun i =>
      BlockTools.mono (fun _ t => ⟨⟨p,t.2,t.1⟩,m,t.2⟩) ((h x p).2 i)⟩

theorem localCore {u : U}
    (many : ∀ i, Many (b i) (fun w => ∀ x, A u x → A w x)) :
    spoke R b A u v ↔ core R b (A u) v := by
  constructor
  · rintro ⟨P,Q,h,p⟩
    exact ⟨P u,restrict h u,p⟩
  exact expand many (fun _ p => p)

-- One unavailable spoke disables that vertex in every copy when
-- at least one incident role must use all apex choices.
theorem blocked {n : Nat} {F S : Fin n → V → Prop}
    {i : I} (hi : b i = n) (pos : 0 < n)
    {x : Fin n} (off : ¬F x z) (h : Valid R b F S Q) (u : Fin n) : ¬S u z := by
  intro m
  have q := (h.star u z m).2 i
  rw [hi] at q
  obtain ⟨f,t,_⟩ := q
  have r := (h.base _ _ _ (t ⟨0,pos⟩).1).2
  rw [hi] at r
  exact off (h.star x z (CloneCone.allUsed r x).1).1

end RoleCone
