import FaceOne

namespace FaceLocalDensity
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V} {U X Y : SetOf V}
  {w m d q a k r t : Nat}

def below (C : Family V) (Y : SetOf V) := fun T => C T ∧ sub T Y

/-- A conflict in a set of size m+1 must hit the point missed by each active row. -/
theorem localBound (g : Ground D) (o : Ground Ω) (l : limit D m F) (her : hereditary F)
    (h : bounded D w F) (len : ∀ T, C T → F T ∧ num D T=m)
    (v : num D Y=m+1) : num Ω (below C Y) ≤ w := by
  obtain ⟨Z,z,i,b⟩ := h Y (fun f => by have := l _ f; omega)
  apply Nat.le_trans _ z
  apply (many g).mp
  apply mapMany (fun T x => drop Y x=T) _ (fun _ _ _ p j => p.symm.trans j)
    (enumerate o (below C Y))
  rintro T ⟨c,p⟩
  obtain ⟨x,u,n⟩ := gap (D:=D) (A:=T) (B:=Y) (by rw [(len _ c).2,v]; omega)
  have j : T=drop Y x := same g (fun _ e => ⟨p _ e,fun a => n (a ▸ e)⟩) (by
    have := FaceRows.minus g u
    rw [(len _ c).2]; omega)
  refine ⟨x,Classical.byContradiction (fun e => b (her _ _ ?_ (len _ c).1)),j.symm⟩
  rw [j]
  exact fun _ f => ⟨i _ f,fun a => e (a ▸ f)⟩

theorem lift (g : Ground D) (o : Ground Ω) (i : sub C (layer D U m)) (n : m < num D U)
    (b : ∀ Y, layer D U (m+1) Y → num Ω (below C Y) ≤ w) :
    num Ω C*(m+1) ≤ bin (num D U) m*w := by
  let L := layer D U (m+1)
  let R := fun (T Y : SetOf V) => C T ∧ L Y ∧ sub T Y
  let f := fun (T Y : SetOf V) => @ite Nat (R T Y) (Classical.propDecidable _) 1 0
  have col (T) : sum Ω (f T)=(if C T then 1 else 0)*(num D U-m) := by
    unfold f R
    rw [indicator Ω (fun Y => C T ∧ L Y ∧ sub T Y)]
    by_cases c : C T
    · have e := FaceMass.eq o (FaceComplete.extensions g (q:=1) (i _ c).1 (i _ c).2)
      rw [FaceBinomial.one] at e
      simpa [L,c] using e
    simp [c,num,MoonBound.inside]
  have row (Y) : sum Ω (fun T => f T Y) ≤ (if L Y then 1 else 0)*w := by
    unfold f R
    rw [indicator Ω (fun T => C T ∧ L Y ∧ sub T Y)]
    by_cases c : L Y
    · simpa [below,c] using b Y c
    simp [c,num,MoonBound.inside]
  have z := compare (D:=Ω) row
  rw [← flip Ω Ω f,funext col,scale,indicator,scale,indicator,cells g o] at z
  have e := FaceShadowSize.pascal m (num D U-(m+1))
  rw [show m+1+(num D U-(m+1))=num D U by omega,
      show num D U-(m+1)+1=num D U-m by omega] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < num D U-m by omega)
  rw [Nat.mul_right_comm,Nat.mul_right_comm _ w,← e,Nat.mul_right_comm _ (m+1)]
  exact Nat.mul_le_mul_right _ z

theorem bound (g : Ground D) (o : Ground Ω) (l : limit D m F) (her : hereditary F)
    (h : bounded D w F) (len : ∀ T, C T → F T ∧ num D T=m) (n : m < num D (used C)) :
    num Ω C*(m+1) ≤ bin (num D (used C)) m*w :=
  lift g o (fun _ c => ⟨fun _ t => ⟨_,c,t⟩,(len _ c).2⟩) n
    (fun _ j => localBound g o l her h len j.2)

theorem necessary (o : Ground Ω) (s : Node D C (nil V) d q k)
    (l : limit D (d+q) F) (her : hereditary F) (h : bounded D w F)
    (i : sub C F) (z : bin (q+a-1) q < k) (ha : 0 < a)
    (n : num D (used C)=d+q+a) : k*(d+q+1) ≤ bin (q+a) q*w := by
  have b := bound s.sup.g o l her h (fun T c => ⟨i T c,(FaceSpread.rows s _ c).2⟩) (by omega)
  rw [n] at b
  have v := FaceCompress.rate (scale:=k) (r:=bin (q+a) q) o s z (Nat.le_refl _)
  have j := Nat.le_trans (Nat.mul_le_mul_right (d+q+1) v) (by
    rw [Nat.mul_right_comm (num Ω C)]; exact Nat.mul_le_mul_right _ b)
  rw [Nat.mul_right_comm k,Nat.mul_right_comm _ w,Nat.mul_comm (bin (d+q+a) (d+q)),
    Nat.mul_right_comm (bin (q+a) q)] at j
  exact Nat.le_of_mul_le_mul_right j (FaceSlice.pos (by omega))

/-- Small width forces at least one more point, charging its full section. -/
theorem penalty (z : bin (q+a-1) q < k) (ha : 0 < a) (hk : 2 ≤ k)
    (bad : bin (q+a) q*w < k*(d+1+q+1))
    (cost : t*(d+1+q) < (d+1+q+a+1)*budget a q k d) :
    FaceExact.Lower w (d+1) q k (t+1) := by
  intro V D E P g her l h c
  obtain ⟨C,s,i⟩ := start g l hk (certificate.mp c)
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  apply FaceLink.count.mpr
  apply BlockTools.mono (fun _ j => (i _ j).1)
  apply (many o).mpr
  apply Nat.lt_of_not_ge
  intro b
  have y := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ b) cost
  have n := FaceSpread.supportSize o s z y
  exact Nat.not_le.mpr bad (necessary o s l (down her) h (fun _ v => (i _ v).1.1) z ha n)

theorem upset (l : FaceOne.Level q a k) (ha : 0 < a) (large : 1+q ≤ k)
    (bad : bin (q+a) q*w < k*(1+q+1)) :
    FaceExact.Lower w 1 q k (FaceOne.price q a k+1) := by
  apply penalty (d:=0) l.prev ha l.hk bad
  have v := FaceOne.pos l
  have s := mt (FaceOne.round q a k (FaceOne.price q a k-1)).mpr (show ¬ FaceOne.price q a k ≤ FaceOne.price q a k-1 by omega)
  rw [Nat.sub_mul,Nat.one_mul] at s
  rw [budget, Nat.add_mul, Nat.one_mul, Nat.zero_add]
  omega
end FaceLocalDensity
