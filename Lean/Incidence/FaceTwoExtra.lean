import FaceLocalDensity

namespace FaceTwoExtra
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront FaceOne Cone
open FaceBlocks (nil full)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {H : Family V}
  {m k q w p b : Nat}

theorem last (m : Nat) : bin (m+1) m=m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [bin,diagonal,ih,Nat.add_comm]

theorem pair (q : Nat) : 2*bin (q+2) q=(1+q)*(1+q+1) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show q+1+2=q+2+1 by omega,bin,last,Nat.mul_add,ih]
    rw [show 1+(q+1)=1+q+1 by omega,Nat.add_mul]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem half (l : Level q 2 k) : 1+q ≤ k := by
  have h := l.prev
  rw [show q+2-1=q+1 by omega,last] at h
  omega

/-- On m+2 points, a missing m-set in every (m+1)-set is enough. -/
theorem width (g : Ground D) (o : Ground Ω) (n : D.length=m+2)
    (len : ∀ W, H W → num D W=m) (cnt : num Ω H=b)
    (high : ∀ x, k ≤ num Ω (pin H x)) (small : b ≤ k+m) :
    bounded D m (covered H) := by
  intro X bad
  by_cases v : num D X ≤ m
  · exact ⟨_,v,reflSub _,bad⟩
  obtain ⟨Y,_,j,y⟩ := fill g (A:=nil _) (B:=X) (r:=m+1)
    (fun _ t => t.elim) (by rw [FaceBlocks.zero]; omega) (by omega)
  obtain ⟨x,_,nx⟩ := gap (A:=Y) (B:=full _) (D:=D) (by rw [FaceBlocks.allSize,y,n]; omega)
  have c := splitSize Ω (A:=pin H x) (B:=H) (fun _ i => i.1)
  have u := high x
  have z := cells g o Y m
  rw [y,last] at z
  obtain ⟨W,t,h⟩ := gap (D:=Ω) (A:=rest H (pin H x)) (B:=layer D Y m) (by omega)
  refine ⟨W,Nat.le_of_eq t.2,comp t.1 j,?_⟩
  rintro ⟨T,i,a⟩
  have eq := same g a (t.2.trans (len _ i).symm)
  subst T
  exact h ⟨i,fun b => nx (t.1 x b.2)⟩

theorem small (h : 2*k ≤ (1+q)*(1+q)) : price q 2 k ≤ k+(1+q) := by
  rw [FaceOne.round,Nat.add_mul (1+q) 2,Nat.add_mul k,Nat.mul_comm k]
  omega

theorem narrow (l : Level q 2 k) (h : 2*k ≤ (1+q)*(1+q)) (le : 1+q ≤ p) :
    FaceExact.Exact p (1+q) 1 q k (price q 2 k) := by
  have g := FaceBlocks.ground (1+q+2)
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨H,v,len,j⟩ := FaceOne.rows l g o List.length_finRange
  exact ⟨FaceBinomial.lower l.prev l.hk _ _,
    realize g o v (FaceOne.pos l) len j (width g o List.length_finRange len v j (small h))
      (by omega) le⟩

theorem penalty (l : Level q 2 k) (h : (1+q)*w < 2*k) :
    FaceExact.Lower w 1 q k (price q 2 k+1) := by
  apply FaceLocalDensity.upset l (by decide) (half l)
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  rw [← Nat.mul_assoc, pair, Nat.mul_right_comm (1+q),← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)

theorem threshold (l : Level q 2 k) (le : 1+q ≤ p) :
    FaceExact.Exact p (1+q) 1 q k (price q 2 k) ↔ 2*k ≤ (1+q)*(1+q) := by
  refine ⟨fun e => Nat.le_of_not_gt (fun t => ?_),fun h => narrow l h le⟩
  exact FaceExact.excludes (penalty l t) e.2
end FaceTwoExtra
