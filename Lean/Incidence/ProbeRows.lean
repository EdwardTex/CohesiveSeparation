import CloneCone
import UniformChange

namespace ProbeRows
open Cone UniformChange
variable {d : Nat} (a b : Fin (d+1))

-- A contact between two shores of size d+1. Only the first hole
-- is editable. The other stays open throughout.
def edge (on : Prop) (i j : Fin (d+1)) :=
  (i ≠ a ∨ j ≠ a ∨ on) ∧ (i ≠ b ∨ j ≠ b)

theorem symm (on : Prop) (i j : Fin (d+1)) :
    edge a b on i j ↔ edge a b on j i := by
  unfold edge
  simp only [or_left_comm,or_comm]

theorem offDiag {i j : Fin (d+1)} (ne : i ≠ j) (on : Prop) :
    edge a b on i j := by
  unfold edge
  grind

theorem degree (i : Fin (d+1)) (on : Prop) : Many d (edge a b on i) := by
  have top : Many (d+1) (fun _ : Fin (d+1) => True) :=
    ⟨id, fun _ => trivial, fun _ _ h => h⟩
  exact BlockTools.mono (fun _ z => offDiag a b (Ne.symm z.2) on) (remove top i)

theorem hole (on : Prop) : ¬edge a b on b b :=
  fun h => h.2.elim (fun n => n rfl) (fun n => n rfl)

theorem peers (other : a ≠ b) {i : Fin (d+1)} (ok : i ≠ b) (j : Fin (d+1)) :
    edge a b True i j ↔ edge a b True a j := by
  simp [edge,ok,other]

theorem one (other : a ≠ b) (i j : Fin (d+1)) :
    edge a b True i j ↔ edge a b False i j ∨ (i = a ∧ j = a) := by
  unfold edge
  grind

-- At level d+1 any survivor would force an entire opposite shore,
-- including the vertex at the permanent hole.
def feas (k : Nat) (on : Prop) (A B : Fin (d+1) → Prop) :=
  (∀ i, A i → Many k (fun j => edge a b on i j ∧ B j)) ∧
  (∀ j, B j → Many k (fun i => edge a b on i j ∧ A i))

theorem low (on : Prop) : feas a b d on (fun _ => True) (fun _ => True) := by
  constructor
  · exact fun i _ => BlockTools.mono (fun _ p => ⟨p,trivial⟩) (degree a b i on)
  · exact fun j _ => BlockTools.mono (fun i p =>
      ⟨(symm a b on j i).mp p,trivial⟩) (degree a b j on)

theorem high {on A B} (h : feas a b (d+1) on A B) :
    (∀ i, ¬A i) ∧ (∀ j, ¬B j) := by
  constructor
  · intro i m
    have l := (CloneCone.allUsed (h.1 i m) b).2
    exact hole a b on (CloneCone.allUsed (h.2 b l) b).1
  · intro j m
    have l := (CloneCone.allUsed (h.2 j m) b).2
    exact hole a b on (CloneCone.allUsed (h.1 b l) b).1

end ProbeRows
