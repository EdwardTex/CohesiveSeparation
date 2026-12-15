import CascadeLevels
open Layers Flat CoreTruss
open scoped Classical
namespace Cascade
open Part
variable {m : Nat}

theorem mindeg (m : Nat) : Minima.DegreeFloor (vertices m) (graph 1) (m+3) := by
  intro a
  have h (i : Part) : 3 + diag 1 i ≤ total 0 (adj 1 i) ∧
      total 0 (adj 1 i) + 1 ≤ total 1 (adj 1 i) := by cases i <;> decide +kernel
  have t := minusOne (fun v : Node m => adj 1 a.1 v.1) a
  rw [weighted (m:=m) (adj 1 a.1)] at t
  have s : graph 1 a = fun v => adj 1 a.1 v.1 && decide (v ≠ a) := by funext v; simp [graph,ne_comm]
  rw [s]
  have p := h a.1
  have i := (affine (fun n => total n (adj 1 a.1)) (fun _ => incr _ _) m).1 p.2
  unfold diag at p
  omega

theorem few {k : Nat} (A : Node m → Bool) (hi : ∀ i, A i = true →
    core (vertices m) (graph 0) k A i = true) (hq : A (rep m q) = true) : k ≤ m+3 := by
  let f := fun i : Part => i==w || i==B || i==q || i==s
  have n : total m f = m+4 := by simp [total,parts,size,f]
  have small (t : ∃ a, A a = true ∧ f a.1 = true ∧ ∀ v, graph 0 a v = true → A v = true → f v.1 = true) : k ≤ m+3 := by
    obtain ⟨a,h,e,u⟩ := t
    have l := of_decide_eq_true (Bool.and_eq_true_iff.mp (hi _ h)).2
    have p := minusOne (fun z : Node m => f z.1) a
    rw [weighted (m:=m) f,n,e] at p
    have i : k ≤ (vertices m).countP (fun z => f z.1 && decide (z ≠ a)) := by
      apply Nat.le_trans l; apply countMono
      intro v c; obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp c
      exact Bool.and_eq_true_iff.mpr ⟨u _ g b,decide_eq_true (by rintro rfl; simp [loop] at g)⟩
    simp only [if_true] at p; omega
  by_cases p : A (rep m s) = true
  · apply small; refine ⟨rep m s,p,rfl,?_⟩
    intro v h _
    have t (i : Part) : adj 0 s i = true → f i = true := by cases i <;> decide +kernel
    exact t _ (Bool.and_eq_true_iff.mp h).1
  -- q has one extra neighbour x. Deleting s gives the same degree bound.
  have l := of_decide_eq_true (Bool.and_eq_true_iff.mp (hi _ hq)).2
  let g := fun i : Part => i==w || i==B || i==x
  have t (i : Part) : adj 0 q i = true → i=s ∨ g i = true := by cases i <;> decide +kernel
  have bound : k ≤ (vertices m).countP (fun z => g z.1) := by
    apply Nat.le_trans l; apply countMono
    intro v h
    obtain ⟨e,a⟩ := Bool.and_eq_true_iff.mp h
    rcases t _ (Bool.and_eq_true_iff.mp e).1 with c|c
    · have r : v = rep m s := (one v (by rw [c]; rfl)).trans (by rw [c])
      exact (p (r ▸ a)).elim
    exact c
  rw [weighted g] at bound
  have eq : total m g = m+3 := by simp [total,parts,size,g]
  omega

theorem fixedCore (m : Nat) (a : Node m) (k : Nat) :
    Member (vertices m) (graph 1) k a ↔ Member (vertices m) (graph 0) k a := by
  constructor
  · rintro ⟨A,g,c⟩
    refine ⟨A,g,fun i h => Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true ?_⟩⟩
    apply Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (c _ h)).2)
    apply countMono
    intro v p
    obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp p
    exact Bool.and_eq_true_iff.mpr ⟨((edit m).2.2 i v).mpr (.inl e),t⟩
  rintro ⟨A,g,c⟩
  by_cases t : A (rep m q) = true
  · exact (Minima.coreFloor _ _ _).mp (fun i => Nat.le_trans (few A c t) (mindeg m i)) a
  refine ⟨A,g,fun i h => Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true ?_⟩⟩
  apply Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (c _ h)).2)
  apply countMono
  intro v p
  obtain ⟨e,j⟩ := Bool.and_eq_true_iff.mp p
  apply Bool.and_eq_true_iff.mpr; refine ⟨?_,j⟩
  rcases ((edit m).2.2 i v).mp e with u|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact u
  · contradiction
  contradiction
#print axioms fixedCore
end Cascade
