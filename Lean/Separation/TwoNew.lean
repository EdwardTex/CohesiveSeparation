import DoubleFaces
import JointThreshold
open Flat Layers CoreTruss Tight ExactChannels
open scoped Classical
namespace DoubleBirth
open Part

theorem levels {m : Nat} (i j : Node m)
    (h : diff (vertices m) (graph 1) (graph 0) i j = true) (t : Nat) :
    (InUnd (vertices m) t (graph 1) i j ↔ t ≤ m+2) ∧
    (InUnd (vertices m) t (graph 0) i j ↔ t ≤ m+3) := by
  obtain ⟨e,_⟩ := of_decide_eq_true h
  have f := (moved e).2.mpr ((exactMove e).mp (of_decide_eq_true h).2)
  have old (k) (p : InUnd (vertices m) k (graph 1) i j) : k ≤ m+2 :=
    Classical.byContradiction fun g => f (JointThreshold.lower _ _ _ _ (by omega) p)
  refine ⟨⟨old t,fun l => JointThreshold.lower _ _ _ _ l
    ⟨_,sym 1,fun _ _ t => t,good 1 2 (by simp),e⟩⟩,
    ⟨?_,fun l => JointThreshold.lower _ _ _ _ l (moved e).1⟩⟩
  rintro ⟨J,g,p,c,d⟩
  by_cases edge : J (rep m x) (rep m q) = true
  · rw [←ceiling]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono _ _ _ _ p _ _ (c _ _ edge))).2
  have sub : Sub J (graph 1) := by
    intro a b e
    rcases ((edit m).2.2 a b).mp (p _ _ e) with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r
    · contradiction
    exact (edge ((g _ _).trans e)).elim
  have := old t ⟨J,g,sub,c,d⟩
  omega

theorem quadratic (r : Nat) (hr : 3 ≤ r) :
    ∃ (V : Type) (D : List V) (G H : Rel V) (u v : V) (Q F : V → Prop),
      D.Nodup ∧ (∀ i, i ∈ D) ∧ D.length = 6*r+6 ∧ Sym G ∧ Sym H ∧
      (∀ i, G i i = false ∧ H i i = false) ∧ Single G H u v ∧
      Q ≠ F ∧ (∀ S, MaxOn G D S → MaxOn H D S) ∧
      (∀ S, MaxOn H D S ∧ ¬MaxOn G D S ↔ S=Q ∨ S=F) ∧
      (∀ i k, Member D G k i ↔ Member D H k i) ∧
      twiceEdges D (diff D G H) = 2*(3*(r*r)-r-1) ∧
      (∀ i j, diff D G H i j = true → ∀ t,
        (InUnd D t G i j ↔ t ≤ r-1) ∧ (InUnd D t H i j ↔ t ≤ r)) := by
  let m := r-3
  have eq : r=m+3 := by omega
  refine ⟨Node m,vertices m,graph 1,graph 0,rep m x,rep m q,side true,side false,
    distinct m,all,?_,sym 1,sym 0,fun i => ⟨loop i 1,loop i 0⟩,edit m,
    (pair m).1,(pair m).2.1,(pair m).2.2,fixedCore m,?_,?_⟩
  · rw [length]; omega
  · simpa only [eq] using count m
  intro i j e t
  rw [show r-1=m+2 by omega,eq]
  exact levels i j e t
#print axioms quadratic
#print axioms levels
end DoubleBirth
