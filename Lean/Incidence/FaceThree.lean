import FaceComponents

namespace FaceThree
open DeltaFamily FaceCount FaceProduct FaceBranch FaceDeficit FaceRows FaceCluster Cone
open FaceCube (tops)
open FaceRate (bound price)
open Mass (num)
variable {V : Type} {C P : Family V} {D : List V} {E X Z : SetOf V}
  {p d q r s k : Nat}

theorem start (hp : 3 ≤ p) (a : d+2 ≤ p) :
    bound (p-1) q (d+2) = price (p-1) q (d+2) := by
  by_cases h : p-1 ≤ q ∧ d+2=p-1+1
  · rw [bound,if_pos h,h.2,FaceRate.critical (by omega),if_pos h.1]
  rw [bound,if_neg h,FaceRate.normal (fun t => h ⟨t.1,by have := t.2.1; omega⟩)]

/-- The sharp lower bound counts physical maximal faces through the common
    prefix, even if some extensions were omitted from the certificate. -/
theorem maximalCount {C : Family V} {X : SetOf V} {d : Nat} (t : Site D p d q C P X) :
    Many (bound (p-1) q (d+2)) (tops P X) := by
  have hp := t.hp
  by_cases l : d+2 ≤ p
  · rw [start hp l]
    exact BlockTools.mono t.ok (FaceRows.rows t)
  rw [bound,if_neg (by omega)]
  by_cases base : d=2*p-3
  · subst d
    rw [show 2*p-3+2 = 1+(p-1)*2 by omega,shift (by omega),
      FaceProduct.base (by omega : 1 < p-1),show p-1+1=p by omega,
      Nat.pow_succ,Nat.pow_one,Nat.mul_assoc,Nat.mul_comm p 2]
    exact FaceComponents.baseCase t
  by_cases big : Many (rate (p-1) (d+2)) C
  · exact BlockTools.mono t.ok big
  have a := density t (by omega) big
  obtain ⟨Z,u,n,h⟩ := physical t
  have e := exactSize a u h (missing t n)
  have m := drops t.g a e
  have miss : ¬occurs (tops P X) Z := fun ⟨_,w,i⟩ => n (t.her _ _ i w.1.1)
  have next (x) (i : Z x) :
      Many (rate (p-1) (d-(p-1)+2)) (single (tops P X) Z x) := by
    have r := maximalCount (pin t m i (show num D Z = p-1+1 by rw [e.size]; omega) (by omega))
    rw [bound,if_neg (by omega)] at r
    exact BlockTools.mono (fun _ w => ⟨⟨w.1,fun _ j => w.2 _ (.inl j)⟩,
      fun _ j => w.2 _ (.inr j)⟩) r
  have v := total t.g miss (FaceProduct.positive _ _) next
  rw [e.size] at v
  have z := cost (b:=p-1) (n:=d+2) (by omega) (Nat.le_refl (p-1))
  rw [show p-1+1=p by omega,show d+2-(p-1)=d-(p-1)+2 by omega] at z
  exact BlockTools.weaken z v
termination_by d
decreasing_by omega

theorem fromRows (g : Ground D) (hp : 3 ≤ p) (her : hereditary P) (width : bounded D p P)
    (cap : top P D s) (a : num D E ≤ r) (l : r ≤ s) (h : 3 ≤ k)
    (ne : ∃ W, C W) (ok : ∀ W, C W → sub E W ∧ P W ∧ num D W = s)
    (rel : relative D E r k C) : Site D p (r-num D E) (s-r) C P E := by
  refine ⟨g,hp,her,width,ne,fun W w => ⟨cap W (ok _ w).2.1 (ok _ w).2.2,(ok _ w).1⟩,
    fun W w => by rw [(ok _ w).2.2]; omega,?_⟩
  rintro Z ⟨W,w,i⟩ b
  have z : num D (union E Z) ≤ num D E + num D Z := Mass.union D (fun _ _ j => j)
  obtain ⟨Y,v,u,t⟩ := fill g (A:=union E Z) (B:=W) (r:=r)
    (fun _ j => j.elim ((ok _ w).1 _) (i _)) (by omega) (by rw [(ok _ w).2.2]; exact l)
  exact BlockTools.mono (fun _ j => ⟨j.1,fun _ y => j.2 _ (v _ (.inr y))⟩)
    (BlockTools.weaken h (rel _ w Y (fun _ j => v _ (.inl j)) u t))

theorem localBound (g : Ground D) (hp : 3 ≤ p) (her : hereditary P) (width : bounded D p P)
    (cap : top P D s) (a : num D E ≤ r) (l : r ≤ s) (h : 3 ≤ k)
    (f : FaceShadow.feasible D E r s k P) :
    Many (bound (p-1) (s-r) (r-num D E+2)) (birth P E) := by
  obtain ⟨_,ne,ok,rel⟩ := f
  exact BlockTools.mono (fun _ v => birthIff.mpr v)
    (maximalCount (fromRows g hp her width cap a l h ne ok rel))

/-- The obstruction width p and the number of edited points may differ. -/
theorem promotion (g : Ground D) (hp : 3 ≤ p) (her : hereditary P) (width : bounded D p P)
    (cap : top P D s) (a : num D E ≤ r) (l : r ≤ s) (h : 3 ≤ k)
    (change : gain P D E r s k) :
    Many (bound (p-1) (s-r) (r-num D E+2)) (birth P E) :=
  localBound g hp her width cap a l h (extract her change)

theorem uniformPromotion (g : Ground D) (hp : 3 ≤ p) (u : FaceShadow.uniform D p P)
    (cap : top P D s) (edit : num D E = p) (a : p ≤ r) (l : r ≤ s) (h : 3 ≤ k)
    (change : gain P D E r s k) :
    Many (if p-1 ≤ s-r ∧ r-p+2=p then 2*p-1 else
      p^((r-p+2)/(p-1))*((r-p+2)%(p-1)+1)) (birth P E) := by
  have t := promotion g hp (FaceShadow.her u) (boundedOfUniform u) cap
    (by rw [edit]; exact a) l h change
  rw [edit,bound,rate,show p-1+1=p by omega,show 2*(p-1)+1=2*p-1 by omega] at t
  exact t

end FaceThree
