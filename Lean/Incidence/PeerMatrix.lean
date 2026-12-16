import CloneCone

namespace PeerMatrix
open Cone

-- k peers and the marked centre supply k+1 slots.
variable {I J : Type} {k : Nat} {M : I → J → Prop} {R : I → Prop} {C : J → Prop}

def full (k : Nat) (on : Prop) :=
  Many (k+1) (fun i : Fin (k+1) => i ≠ 0 ∨ on)

theorem switch (on : Prop) : full k on ↔ on := by
  constructor
  · intro h
    exact (CloneCone.allUsed h 0).resolve_left (fun e => e rfl)
  exact fun p => ⟨id,fun _ => .inr p,fun _ _ e => e⟩

-- A collector has k permanent contacts and one contact per live child.
def collect (k : Nat) (S : I → Prop) :=
  Many (k+1) (fun x : Sum (Fin k) I => Sum.elim (fun _ => True) S x)

theorem someChild (S : I → Prop) : collect k S ↔ ∃ i, S i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    have z : Many (k+1) (fun _ : Fin k => True) := by
      apply mapMany (fun x i => x = Sum.inl i) _ _ h
      · intro x p
        cases x with
        | inl i => exact ⟨i,trivial,rfl⟩
        | inr i => exact (none ⟨i,p⟩).elim
      · intro u v i eq same
        exact eq.trans same.symm
    have := BlockTools.finite _ z
    omega
  rintro ⟨i,p⟩
  have m : Many k (fun z : Sum (Fin k) I => ∃ j, z = Sum.inl j) :=
    ⟨Sum.inl, fun j => ⟨j,rfl⟩, fun _ _ h => Sum.inl.inj h⟩
  have more := BlockTools.addOne (Sum.inr i) m (by rintro ⟨j,h⟩; contradiction)
  apply BlockTools.mono _ more
  rintro x (rfl | ⟨j,rfl⟩)
  · exact p
  · trivial

def cell (k : Nat) (M : I → J → Prop) (R : I → Prop) (C : J → Prop) (i : I) (j : J) :=
  M i j ∧ full k (R i) ∧ full k (C j)

def row (k : Nat) (M : I → J → Prop) (R : I → Prop) (C : J → Prop) (i : I) :=
  collect k (cell k M R C i)

def root (k : Nat) (M : I → J → Prop) (R : I → Prop) (C : J → Prop) :=
  collect k (row k M R C)

theorem product : root k M R C ↔ ∃ i j, M i j ∧ R i ∧ C j := by
  simp only [root,row,cell,someChild,switch]

def changed (k : Nat) (M : I → J → Prop) (R R' : I → Prop) (C C' : J → Prop) :=
  (∃ i j, ¬cell k M R C i j ∧ cell k M R' C' i j) ∨
  (∃ i, ¬row k M R C i ∧ row k M R' C' i) ∨
  (¬root k M R C ∧ root k M R' C')

theorem first {R' : I → Prop} {C' : J → Prop} (neg : ¬root k M R C) :
    changed k M R R' C C' ↔ ∃ i j, M i j ∧ R' i ∧ C' j := by
  rw [← product (k:=k)]
  constructor
  · rintro (⟨i,j,_,h⟩|⟨i,_,h⟩|⟨_,h⟩)
    · exact someChild _ |>.mpr ⟨i,(someChild _).mpr ⟨j,h⟩⟩
    · exact (someChild _).mpr ⟨i,h⟩
    · exact h
  exact fun h => .inr (.inr ⟨neg,h⟩)

end PeerMatrix
