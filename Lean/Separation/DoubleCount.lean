import DoubleLevels
open Flat Layers CoreTruss Tight
open scoped Classical
namespace DoubleBirth
open Part
variable {m : Nat}
def mark (i j : Part) := decide (1 ≤ code i j ∧ code i j < 7)

noncomputable def diff {V : Type} (D : List V) (G H : Rel V) : Rel V :=
  fun a b => decide (G a b = true ∧ ∃ t, ¬InUnd D t G a b ∧ InUnd D t H a b)

theorem same (a b : Node m) :
    diff (vertices m) (graph 1) (graph 0) a b = mark a.1 b.1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [diff,mark,decide_eq_true_eq]
  by_cases e : graph 1 a b = true
  · rw [exactMove e]
    have h := (Bool.and_eq_true_iff.mp e).1
    simp [adj] at h; grind
  have p : ¬(1 ≤ code a.1 b.1 ∧ code a.1 b.1 < 7) := by
    intro h; apply e
    have no : a ≠ b := by
      rintro rfl
      have t (i : Part) : ¬(1 ≤ code i i ∧ code i i < 7) := by cases i <;> decide +kernel
      exact t _ h
    simp [graph,adj,no]; omega
  simp [e,p]

theorem weightedSum (m : Nat) (p : Part → Nat) :
    ((vertices m).map (fun a => p a.1)).sum =
    (parts.map (fun i => size m i * p i)).sum := by
  unfold vertices
  generalize parts = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_append,ExactChannels.appSum,ih,List.map_cons,List.sum_cons]
    simp [group,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]

def rowVal (m : Nat) (i : Part) : Nat :=
      match i with
      | X => 2*m+4
      | Y | Z => 2*m+6
      | B => 1
      | x => 3*m+7
      | y => m+3
      | z => m+2
      | w => 1
      | _ => 0

theorem row (m : Nat) (i : Part) : total m (mark i) = rowVal m i := by
  have l : total 0 (mark i) = rowVal 0 i := by cases i <;> decide +kernel
  have r : total 1 (mark i) = rowVal 1 i := by cases i <;> decide +kernel
  induction m with
  | zero => exact l
  | succ m ih =>
    have w := incr (mark i) m
    rw [l,r,ih] at w
    have t : rowVal (m+1) i + rowVal 0 i = rowVal m i + rowVal 1 i := by
      cases i <;> simp [rowVal] <;> omega
    omega

theorem count (m : Nat) :
    ExactChannels.twiceEdges (vertices m) (diff (vertices m) (graph 1) (graph 0)) =
      2*(3*((m+3)*(m+3))-(m+3)-1) := by
  have h (a : Node m) :
      (vertices m).countP (diff (vertices m) (graph 1) (graph 0) a) = total m (mark a.1) := by
    rw [←weighted (mark a.1)]
    apply List.countP_congr
    intro b _; rw [same]
  unfold ExactChannels.twiceEdges
  simp only [h]
  rw [weightedSum m (fun i => total m (mark i))]
  simp [parts,row,rowVal,size,Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
  <;> simp only [Nat.mul_comm m 2,Nat.mul_comm m 3,Nat.mul_comm (m*m) 2,Nat.mul_comm (m*m) 3,Nat.mul_assoc 2 m m,Nat.mul_assoc 3 m m] <;> omega
#print axioms count
end DoubleBirth
