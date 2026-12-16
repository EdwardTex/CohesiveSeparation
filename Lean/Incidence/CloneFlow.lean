import CloneCone

/- Two rotations on a bidirected tripartite cone. The forward rotation
   may have missing spokes. Reverse flow requires a forward leg. -/
namespace CloneFlow
open Cone CloneCone
variable {V : Type} {H : V → V → Prop} {k : Nat} {J F R : Fin k → V → Prop}
  {v w : V} {i : Fin k}

def dom (J : Fin k → V → Prop) (v : V) := ∀ j, J j v

/-- Necessary conditions only. Flow roles sharing a third vertex give
    at most one unit. No restriction on the reverse rotation's input. -/
structure Pair (H : V → V → Prop) (k : Nat) (J F R : Fin k → V → Prop) : Prop where
  forward : valid H k J F
  backward : valid H k (fun _ _ => True) R
  flow : ∀ i v, R i v → Many k (fun w => H v w ∧ (F i w ∨ base H k F v w))

theorem upper (p : Pair H k J F R) (a : F i v) : core H k (dom J) v :=
  (tight i).mp ⟨F,p.forward,a⟩

theorem neighbors (p : Pair H k J F R) (a : R i v) :
    Many k (fun w => H v w ∧ core H k (dom J) w) := by
  apply BlockTools.mono _ (p.flow i v a)
  rintro w ⟨b,c⟩
  exact ⟨b,upper p (c.elim id (fun t => (allUsed t.2 i).2))⟩

def gap (H : V → V → Prop) (k : Nat) (J : Fin k → V → Prop) :=
  ∀ v, Many k (fun w => H v w ∧ core H k (dom J) w) → dom J v

theorem reverse (p : Pair H k J F R) (g : gap H k J) (a : R i v) :
    core H k (dom J) v :=
  extend (g v (neighbors p a)) (neighbors p a)

theorem reverseEdge (p : Pair H k J F R) (g : gap H k J) (j : Fin k)
    (a : base H k R v w) : H v w ∧ core H k (dom J) v ∧ core H k (dom J) w :=
  ⟨a.1,reverse p g (allUsed a.2 j).1,reverse p g (allUsed a.2 j).2⟩

theorem realize (H : V → V → Prop) (k : Nat) (J : Fin k → V → Prop) :
    Pair H k J (spoke H k J) (spoke H k J) := by
  have m := greatest H k J
  exact ⟨m,fun i v a => ⟨trivial,(m i v a).2⟩,
    fun i v a => BlockTools.mono (fun _ b => ⟨b.1.1,.inl b.2⟩) (m i v a).2⟩

theorem both (g : gap H k J) (i : Fin k) :
    (∃ F R, Pair H k J F R ∧ (F i v ∨ R i v)) ↔ core H k (dom J) v := by
  constructor
  · rintro ⟨F,R,p,a⟩
    exact a.elim (upper p) (reverse p g)
  exact fun t => ⟨_,_,realize H k J,.inl ((tight i).mpr t)⟩

end CloneFlow
