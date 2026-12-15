import PartCore
import PartStrip

/- Unit demands in three parts give a directed in/out core.
   With four colors a rule can ask for both inputs independently. -/
namespace GapCore
open SilentCore PartCore
open PartCore.Color
variable {V : Type} {G A : Dig V} {c : V → Color}

def next : Color → Color
  | .A => .B
  | .B => .C
  | .C => .A

def dir (c : V → Color) (G : Dig V) (x y : V) := G x y ∧ next (c x) = c y

theorem cyclic (sym : TriangleBlock.Sym G) (S : V → Prop) :
    Part.Good c G (fun _ => 1) S ↔ Closed (dir c G) S := by
  constructor
  · intro g x m
    have f : c x ≠ next (c x) := by cases c x <;> decide
    have b : c x ≠ next (next (c x)) := by cases c x <;> decide
    obtain ⟨y,l,p,e⟩ := Part.get (Nat.lt_succ_self 0) (g x m _ f)
    obtain ⟨z,j,q,h⟩ := Part.get (Nat.lt_succ_self 0) (g x m _ b)
    refine ⟨⟨y,l,p,e.symm⟩,z,j,sym _ _ q,?_⟩
    rw [h]
    cases c x <;> rfl
  intro g x m i n
  obtain ⟨⟨y,l,p,e⟩,z,j,q,h⟩ := g x m
  have alt : c y = i ∨ c z = i := by
    revert n
    rw [←e,←h]
    cases i <;> cases c z <;> decide
  exact alt.elim (fun a => Part.one (v:=y) ⟨l,p,a⟩)
    (fun a => Part.one (v:=z) ⟨j,sym _ _ q,a⟩)

theorem three (sym : TriangleBlock.Sym G) (x : V) :
    Part.core c G (fun _ => 1) x ↔ Active (dir c G) x :=
  ⟨fun ⟨S,m,h⟩ => ⟨S,m,(cyclic sym S).mp h⟩,
   fun ⟨S,m,h⟩ => ⟨S,m,(cyclic sym S).mpr h⟩⟩

theorem close {s t : V} {r : V → Nat} {n : Nat} (sym : TriangleBlock.Sym G)
    (order : Ordered A r) (bound : ∀ i, r i < n) (b : dir c G = back A s t) :
    (∃ x, Part.core c G (fun _ => 1) x) ↔ Path A s t := by
  simp only [three sym,b]
  exact ⟨fun ⟨x,p⟩ => Classical.byContradiction fun z => negative order bound z x p,
    fun p => ⟨s,positive p⟩⟩

section Four
open PartStrip
variable {E : Type} {N : Net V E} {b : E → Prop}

inductive Point (V E : Type) where
  | gate : V → Point V E
  | rule : E → Point V E
  | wire : E → Bool → Point V E
  | port : E → Point V E
open Point

def terminal (N : Net V E) (e : E) : Bool → Point V E
  | true => gate (N.right e)
  | false => match N.left e with
    | none => port e
    | some i => gate i

/-- Exactly the remaining tests after all nonreserved colors are padded. -/
structure OK (N : Net V E) (b : E → Prop) (S : Point V E → Prop) : Prop where
  output : ∀ i, S (gate i) → ∃ e, N.out e = i ∧ S (rule e)
  inputs : ∀ e, S (rule e) → ∀ k, S (wire e k)
  both : ∀ e k, S (wire e k) → S (rule e) ∧ S (terminal N e k)
  enabled : ∀ e, S (port e) → b e ∧ S (wire e false)

theorem project {S : Point V E → Prop} (u : OK N b S) :
    post N b (fun i => S (gate i)) := by
  intro i p
  obtain ⟨e,f,j⟩ := u.output _ p
  refine ⟨e,f,(u.both _ _ (u.inputs _ j true)).2,?_⟩
  have g := (u.both _ _ (u.inputs _ j false)).2
  cases h : N.left e with
  | some v => simpa only [terminal,h] using g
  | none =>
    have a : S (port e) := by simpa only [terminal,h] using g
    exact (u.enabled e a).1

def take (N : Net V E) (b : E → Prop) (X : V → Prop) : Point V E → Prop
  | gate i => X i
  | rule e | wire e _ => selected N b X e
  | port e => N.left e = none ∧ selected N b X e

theorem expand {X : V → Prop} (p : post N b X) : OK N b (take N b X) := by
  constructor
  · intro i a
    obtain ⟨e,m,u⟩ := p i a
    exact ⟨e,m,m.symm ▸ (show X i from a),u⟩
  · exact fun _ h _ => h
  · intro e k f
    have a : selected N b X e := f
    refine ⟨a,?_⟩
    cases k with
    | true => exact a.2.1
    | false =>
      have t := a.2.2
      cases q : N.left e with
      | some i => simpa only [terminal,q,take] using (show X i by simpa [q] using t)
      | none => simpa only [terminal,q,take] using (show N.left e = none ∧ selected N b X e from ⟨q,a⟩)
  · rintro e ⟨q,s⟩
    have m := s.2.2
    exact ⟨by simpa only [q] using m,s⟩

theorem gateExact (N : Net V E) (b : E → Prop) (i : V) :
    (∃ S, OK N b S ∧ S (gate i)) ↔ ∃ X, post N b X ∧ X i :=
  ⟨fun ⟨_,p,u⟩ => ⟨_,project p,u⟩,fun ⟨_,p,u⟩ => ⟨_,expand p,u⟩⟩

end Four
end GapCore
