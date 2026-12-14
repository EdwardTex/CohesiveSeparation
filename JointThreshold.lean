import CascadeCount
open Flat Layers CoreTruss Tight ExactChannels
open scoped Classical
namespace JointThreshold
variable {V : Type} {D : List V} {G H : Rel V} {x y : V}

-- If one old truss label changes, there must be two distinct changed maximal cliques.
theorem necessary (a : Sym G) (b : Sym H) (loop : ∀ i, H i i = false)
    (all : ∀ z, z ∈ D) (nd : D.Nodup) (ins : Single G H x y)
    (change : ∃ i j, Cascade.diff D G H i j = true) :
    ∃ S T, Change D G H S ∧ Change D G H T ∧ S ≠ T := by
  obtain ⟨i,j,h⟩ := change
  obtain ⟨e,t,l,r⟩ := of_decide_eq_true h
  apply Classical.byContradiction; intro no
  have n : OneChange.Alone D G H := fun S T p q =>
    Classical.byContradiction fun g => no ⟨S,T,p,q,g⟩
  exact l ((OneChange.frozen a b loop all nd ins n i j e t).mpr r)

theorem lower (D : List V) (G : Rel V) (x y : V) {i j : Nat} (l : i ≤ j)
    (h : InUnd D j G x y) : InUnd D i G x y := by
  obtain ⟨F,s,m,k,e⟩ := h
  refine ⟨F,s,m,fun u v p => Bool.and_eq_true_iff.mpr ⟨p,decide_eq_true ?_⟩,e⟩
  exact Nat.le_trans l (of_decide_eq_true (Bool.and_eq_true_iff.mp (k _ _ p)).2)

open Cascade Cascade.Part
theorem levels {m : Nat} (i j : Node m)
    (h : diff (vertices m) (graph 1) (graph 0) i j = true) (t : Nat) :
    (InUnd (vertices m) t (graph 1) i j ↔ t ≤ m+1) ∧
    (InUnd (vertices m) t (graph 0) i j ↔ t ≤ m+2) := by
  obtain ⟨e,_⟩ := of_decide_eq_true h
  have f := (moved e).2.mpr ((exactMove e).mp (of_decide_eq_true h).2)
  have old (k) (p : InUnd (vertices m) k (graph 1) i j) : k ≤ m+1 :=
    Classical.byContradiction fun g => f (lower _ _ _ _ (by omega) p)
  refine ⟨⟨old t,fun l => lower _ _ _ _ l
    ⟨_,Cascade.sym 1,fun _ _ t => t,good 1 1 (by simp),e⟩⟩,
    ⟨?_,fun l => lower _ _ _ _ l (moved e).1⟩⟩
  intro p
  by_cases k : t ≤ m+2
  · exact k
  have q := OneChange.oneLevel (Cascade.sym 1) (Cascade.sym 0) (fun i => loop i 0)
    all (distinct m) (edit m) (fun S T a b c d =>
      ((twoFaces m).1 S |>.mp ⟨a,b⟩).trans (((twoFaces m).1 T).mp ⟨c,d⟩).symm)
    i j e t (by rw [ceiling]; omega)
  have := old t (q.mpr p); omega

-- One new clique, one lost clique. Degree labels are frozen at every threshold.
theorem quadratic (r : Nat) (hr : 2 ≤ r) :
    ∃ (V : Type) (D : List V) (G H : Rel V) (u v : V) (Q F : V → Prop),
      D.Nodup ∧ (∀ i, i ∈ D) ∧ D.length = 6*r+4 ∧ Sym G ∧ Sym H ∧
      (∀ i, G i i = false ∧ H i i = false) ∧ Single G H u v ∧
      Q ≠ F ∧ (∀ S, MaxOn H D S ∧ ¬MaxOn G D S ↔ S=Q) ∧
      (∀ S, MaxOn G D S ∧ ¬MaxOn H D S ↔ S=F) ∧
      (∀ i k, Member D G k i ↔ Member D H k i) ∧
      twiceEdges D (diff D G H) = 2*(3*(r*r)-r) ∧
      (∀ i j, diff D G H i j = true → ∀ t,
        (InUnd D t G i j ↔ t ≤ r-1) ∧ (InUnd D t H i j ↔ t ≤ r)) := by
  let m := r-2
  have eq : r=m+2 := by omega
  refine ⟨Node m,vertices m,graph 1,graph 0,rep m x,rep m q,big,Faces.face big (rep m q),
    distinct m,all,?_,Cascade.sym 1,Cascade.sym 0,fun i => ⟨loop i 1,loop i 0⟩,edit m,
    ?_,(twoFaces m).1,(twoFaces m).2,fixedCore m,?_,?_⟩
  · rw [Cascade.length]; omega
  · intro p
    exact (List.nodup_cons.mp (Cascade.two m).1).1 (List.mem_singleton.mpr p)
  · simpa only [eq] using count m
  intro i j e t
  rw [show r-1=m+1 by omega,eq]
  exact levels i j e t

theorem linear (r : Nat) (hr : 2 ≤ r) :
    ∃ (V : Type) (D : List V) (G H : Rel V) (u v : V) (Q : V → Prop),
      D.Nodup ∧ (∀ i, i ∈ D) ∧ D.length = 2*r ∧ Sym G ∧ Sym H ∧
      (∀ i, G i i = false ∧ H i i = false) ∧ Single G H u v ∧
      (∀ S, Change D G H S ↔ S=Q) ∧
      (∀ i k, (Member D G k i ↔ k ≤ r-1) ∧ (Member D H k i ↔ k ≤ r)) ∧
      (∀ i j, G i j = true → ∀ t, InUnd D t G i j ↔ InUnd D t H i j) := by
  let m := r-1
  obtain ⟨Q,h⟩ := Faces.oneCore m (by omega)
  obtain ⟨d,a,l,s,c,_,t⟩ := coreOnly m
  refine ⟨_,vs m,net false,net true,(false,0),(true,0),Q,d,a,by omega,
    (s false).1,(s true).1,fun i => ⟨(s false).2 i,(s true).2 i⟩,c,h,?_,t⟩
  intro i k; rw [coreExact,coreExact]
  simp [level]; omega
#print axioms necessary
#print axioms levels
#print axioms linear
#print axioms quadratic
end JointThreshold
