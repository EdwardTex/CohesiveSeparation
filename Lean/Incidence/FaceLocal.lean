import FaceAnchor
import FaceDyadic

namespace FaceLocal
open DeltaFamily FaceAnchor FaceBranch FaceCount FaceShadow Mass Cone FaceCube FaceDyadic
variable {V : Type} {P C : Family V} {D : List V} {E X W : SetOf V}
  {r s k h : Nat}

/-- The row recursion uses the support test only above the anchor. -/
theorem binaryRows {W X : SetOf V} (d : Ground D) (cl : ColorLayer.pairwise P) (cap : top P D s)
    (rs : r ≤ s) (k2 : 2 ≤ k) (ok : ∀ T, C T → P T ∧ num D T = s)
    (rel : relative D E r k C)
    (w : C W) (x : sub X W) (pin : sub E X) (n : num D X ≤ r) :
    Many (2^(r-num D X)*k) (fun B => sub X B ∧ C B) := by
  by_cases done : num D X = r
  · rw [done,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    exact BlockTools.mono (fun _ y => y.symm) (rel _ w _ pin x done)
  obtain ⟨Y,j,i,m⟩ := fill d x n ((ok _ w).2.symm ▸ rs)
  obtain ⟨A,B,⟨a,u⟩,⟨b,v⟩,ne⟩ :=
    HubTruss.pair (BlockTools.weaken k2 (rel _ w _ (comp pin j) i m))
  obtain ⟨l,t,c,f,g⟩ := clash cl (cap A (ok A a).1 (ok A a).2)
    (cap B (ok B b).1 (ok B b).2) ne
  have e : ¬X l := fun h => g ⟨_,(ok B b).1,v _ (j _ h),f⟩
  have z : ¬X t := fun h => g ⟨_,(ok A a).1,c,u _ (j _ h)⟩
  have left := binaryRows d cl cap rs k2 ok rel a (X:=put X l)
    (fun _ p => p.elim (comp j u _) (fun q => q.symm ▸ c)) (fun _ p => .inl (pin _ p))
    (by rw [plus d X e]; omega)
  have right := binaryRows d cl cap rs k2 ok rel b (X:=put X t)
    (fun _ p => p.elim (comp j v _) (fun q => q.symm ▸ f)) (fun _ p => .inl (pin _ p))
    (by rw [plus d X z]; omega)
  rw [plus d X e] at left
  rw [plus d X z] at right
  rw [show r-num D X = r-(num D X+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.two_mul]
  exact join left right (fun _ p q => g ⟨_,(ok _ p.2).1,p.1 _ (.inr rfl),q.1 _ (.inr rfl)⟩)
    (fun _ p => ⟨fun _ a => p.1 _ (.inl a),p.2⟩) (fun _ p => ⟨fun _ a => p.1 _ (.inl a),p.2⟩)
termination_by r-num D X
decreasing_by
  · rw [plus d X e]; omega
  rw [plus d X z]; omega

theorem dyadic (d : Ground D) (cl : ColorLayer.pairwise P) (her : hereditary P)
    (cap : top P D s) (rs : r ≤ s) (k2 : 2 ≤ k) (lo : 2^h < k)
    (le : num D E ≤ r) (f : feasible D E r s k P) :
    Many (lower k (h+1) (r-num D E)) (birth P E) := by
  obtain ⟨C,⟨W,c⟩,g,t⟩ := f
  have ok : ∀ T, C T → P T ∧ num D T = s := fun _ a => (g _ a).2
  exact BlockTools.mono (fun _ a => birthIff.mpr a)
    (fromRows d cl her cap rs lo ok (fun _ _ => binaryRows d cl cap rs k2 ok t)
      (reflSub E) c (g W c).1 (by omega))

theorem anchored (d : Ground D) (her : hereditary P) (fl : PartRigid.localFlag P E)
    (cap : top P D s) (rs : r ≤ s) (k2 : 2 ≤ k) (lo : 2^h < k)
    (le : num D E ≤ r) (f : feasible D E r s k P) :
    Many (lower k (h+1) (r-num D E)) (birth P E) := by
  have t : top (cut P E) D s := by
    intro T b m
    have y := cap T (her _ _ (fun _ l => .inr l) b) m
    exact (maximalIff her).mpr ⟨y,fun _ u => y.2 _ b (fun _ j => .inr j) _ (.inl u)⟩
  have p : P E := by
    obtain ⟨_,⟨W,c⟩,g,_⟩ := f
    exact her E W (g W c).1 (g W c).2.1
  exact BlockTools.mono (fun _ b => ((FaceAnchor.births her (reflSub E)).mp b).1)
    (dyadic d (flag p fl) (restrict her) t rs k2 lo le (preserve her f))

end FaceLocal
