import BlockTools

/- A triangle-free base H, independent hubs, and arbitrary hub neighborhoods.
   Store spokes P. A base edge survives exactly when it can use k common hubs. -/
namespace CloneCone
open Cone
variable {V I : Type} {H : V → V → Prop} {k : Nat} {D E : V → Prop}
  {J P : I → V → Prop} {v w : V} {i : I}

def dense (H : V → V → Prop) (k : Nat) (D S : V → Prop) :=
  ∀ v, S v → D v ∧ Many k (fun w => H v w ∧ S w)

def core (H : V → V → Prop) (k : Nat) (D : V → Prop) (v : V) :=
  ∃ S, dense H k D S ∧ S v

theorem stable (H : V → V → Prop) (k : Nat) (D : V → Prop) :
    dense H k D (core H k D) := by
  rintro v ⟨S,h,m⟩
  exact ⟨(h v m).1,BlockTools.mono (fun _ p => ⟨p.1,S,h,p.2⟩) (h v m).2⟩

theorem extend (d : D v) (p : Many k (fun w => H v w ∧ core H k D w)) :
    core H k D v := by
  refine ⟨fun u => u=v ∨ core H k D u,?_,Or.inl rfl⟩
  intro u a
  cases a with
  | inl e => subst u; exact ⟨d,BlockTools.mono (fun _ q => ⟨q.1,.inr q.2⟩) p⟩
  | inr q =>
    have m := stable H k D u q
    exact ⟨m.1,BlockTools.mono (fun _ r => ⟨r.1,.inr r.2⟩) m.2⟩

def base (H : V → V → Prop) (k : Nat) (P : I → V → Prop) (v w : V) :=
  H v w ∧ Many k (fun i => P i v ∧ P i w)

def valid (H : V → V → Prop) (k : Nat) (J P : I → V → Prop) :=
  ∀ i v, P i v → J i v ∧ Many k (fun w => base H k P v w ∧ P i w)

def spoke (H : V → V → Prop) (k : Nat) (J : I → V → Prop) (i : I) (v : V) :=
  ∃ P, valid H k J P ∧ P i v

theorem greatest (H : V → V → Prop) (k : Nat) (J : I → V → Prop) :
    valid H k J (spoke H k J) := by
  rintro i v ⟨P,h,p⟩
  refine ⟨(h i v p).1,BlockTools.mono ?_ (h i v p).2⟩
  rintro w ⟨⟨m,n⟩,q⟩
  exact ⟨⟨m,BlockTools.mono (fun _ a => ⟨⟨P,h,a.1⟩,P,h,a.2⟩) n⟩,P,h,q⟩

theorem slice (p : spoke H k J i v) : core H k (J i) v := by
  refine ⟨spoke H k J i,?_,p⟩
  intro w q
  have h := greatest H k J _ _ q
  exact ⟨h.1,BlockTools.mono (fun _ a => ⟨a.1.1,a.2⟩) h.2⟩

theorem common (h : ∀ j, ∀ u, D u → J j u) (m : Many k (fun _ : I => True))
    (p : core H k D v) : spoke H k J i v := by
  refine ⟨fun _ => core H k D,?_,p⟩
  intro j u q
  have a := stable H k D u q
  exact ⟨h _ _ a.1,BlockTools.mono
    (fun _ b => ⟨⟨b.1,BlockTools.mono (fun _ _ => ⟨q,b.2⟩) m⟩,b.2⟩) a.2⟩

theorem allUsed {F : Fin k → Prop} (m : Many k F) (j : Fin k) : F j := by
  apply Classical.byContradiction
  intro n
  have b := BlockTools.finite _ (BlockTools.addOne j m n)
  omega

theorem forced {J : Fin k → V → Prop} {i : Fin k} (pos : 0 < k)
    (p : spoke H k J i v) (j : Fin k) : spoke H k J j v := by
  obtain ⟨f,h,_⟩ := (greatest H k J i v p).2
  exact (allUsed (h ⟨0,pos⟩).1.2 j).1

/-- Exactly k hubs. Every surviving spoke uses the common neighborhood. -/
theorem tight {J : Fin k → V → Prop} (i : Fin k) :
    spoke H k J i v ↔ core H k (fun w => ∀ j, J j w) v := by
  constructor
  · intro p
    refine ⟨spoke H k J i,?_,p⟩
    intro u q
    exact ⟨fun j => (greatest H k J j u (forced (Nat.zero_lt_of_lt i.isLt) q j)).1,
      BlockTools.mono (fun _ a => ⟨a.1.1,a.2⟩) (greatest H k J i u q).2⟩
  exact common (fun j _ p => p j) ⟨id,fun _ => trivial,fun _ _ e => e⟩

theorem edge {J : Fin k → V → Prop} (i : Fin k) :
    base H k (spoke H k J) v w ↔
    H v w ∧ core H k (fun u => ∀ j, J j u) v ∧ core H k (fun u => ∀ j, J j u) w := by
  refine ⟨fun p => ⟨p.1,(tight i).mp (allUsed p.2 i).1,(tight i).mp (allUsed p.2 i).2⟩,?_⟩
  rintro ⟨a,b,c⟩
  exact ⟨a,id,fun j => ⟨(tight j).mpr b,(tight j).mpr c⟩,fun _ _ e => e⟩

/-- k full hubs decouple all remaining slices, even for many partial hubs. -/
theorem loose (m : Many k (fun j => ∀ u, J j u)) (i : I) :
    spoke H k J i v ↔ core H k (J i) v := by
  refine ⟨slice,fun p => ⟨fun j => core H k (J j),?_,p⟩⟩
  intro j u q
  have lift : ∀ a, core H k (J j) a → ∀ b, (∀ x, J b x) → core H k (J b) a := by
    intro a t b f
    exact ⟨_,fun x r => ⟨f x,(stable H k (J j) _ r).2⟩,t⟩
  have a := stable H k (J j) _ q
  exact ⟨a.1,BlockTools.mono (fun w t => ⟨⟨t.1,BlockTools.mono
    (fun b f => ⟨lift u q b f,lift w t.2 b f⟩) m⟩,t.2⟩) a.2⟩

end CloneCone
