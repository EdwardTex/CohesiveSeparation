import FaceSides
import FaceConflict
import FaceCompress
import FaceLayers

namespace FaceBand
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {P C : Family V} {X : SetOf V}
  {b a n r m d q k p : Nat}

def fits (b m n a : Nat) := a*b^n*((b+1)^b)^m ≤ (b*b^b)^m*(b+1)^n

theorem pad (v : fits b m n a) (l : n ≤ r) : fits b m r a := by
  unfold fits at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,Nat.mul_right_comm,←Nat.mul_assoc]
  exact Nat.mul_le_mul v (Nat.pow_le_pow_left (by omega) _)

theorem step (v : fits b m n a) (t : Nat) : fits b (m+1) (t+n) (t*a) := by
  unfold fits at *
  have z := Nat.mul_le_mul (FaceMean.tangent b t) v
  rw [Nat.pow_add,Nat.pow_succ,Nat.pow_succ,Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))

theorem squeeze (hb : 0 < b) (v : fits b (q+1) n a) (l : n < (b+1)*(q+1)) :
    a ≤ b*(b+1)^q := by
  have h : n ≤ b*(q+1)+q := by rw [Nat.succ_mul] at l; omega
  have z := pad v h
  unfold fits at z
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_pow,Nat.pow_add (b+1),Nat.pow_mul,
    Nat.pow_succ b q] at z
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (Nat.pow_pos hb (n:=b)) (n:=q+1)) (Nat.pow_pos hb (n:=q)))
    (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos b) (n:=b)) (n:=q+1)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))

theorem path (g : Ground D) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (l : fixed D C X m) (i : ∃ T, C T) (b : Nat) :
    fits b m (num D (free C X)) (num Ω C) := by
  induction m generalizing C X with
  | zero =>
    have z : num Ω C ≤ 1 :=
      Mass.solo o.nd (x:=X) (fun T _ t => (same g (l _ t).1 (by rw [(l _ t).2,Nat.add_zero])).symm)
    unfold fits
    simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ z)
      (by rw [Nat.one_mul]; exact Nat.pow_le_pow_left (by omega) _)
  | succ m ih =>
    obtain ⟨W,w⟩ := i
    obtain ⟨v,a,j⟩ := gap (D:=D) (A:=X) (B:=W) (by rw [(l _ w).2]; omega)
    obtain ⟨x,u,r⟩ := FaceCompress.minimum (fun x => Ω.length-num Ω (pin C x))
      (show free C X v from ⟨⟨W,w,a⟩,j⟩)
    let A := closed P (free C X) x
    have z : num Ω C ≤ num D A * num Ω (pin C x) := by
      apply Mass.massCover Ω (MoonBound.inside D A) C (fun y T => T y)
      · intro T _ t
        obtain ⟨y,k,p⟩ := hit cl ok (fun _ h => (l _ h).1) u t
        exact ⟨y,Mass.mem.mpr ⟨g.all _,k⟩,p⟩
      intro y i
      change num Ω (pin C y) ≤ num Ω (pin C x)
      have ry := r y (Mass.mem.mp i).2.1
      have := Mass.maxMass Ω (pin C x)
      have my := Mass.maxMass Ω (pin C y)
      omega
    have t := ih (C:=pin C x) (fun _ j => ok _ j.1) (FaceMass.next g l u.2) u.1
    have y := pad (step t (num D A)) (by rw [Nat.add_comm]; exact fewer (X:=X) ok x D)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ z)) y

theorem points (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d (q+1) k)
    (hb : 0 < b) (h : b*(b+1)^q < k) :
    (b+1)*(d+(q+1)) ≤ num D (free C X) := by
  induction d generalizing C X with
  | zero =>
    rw [Nat.zero_add]
    have l := s.len
    rw [Nat.zero_add] at l
    have z := path s.sup.g o cl ok l s.sup.ne b
    exact Nat.le_of_not_gt fun y => Nat.not_lt_of_ge
      (Nat.le_trans ((many o).mp (FaceFront.rows s)) (squeeze hb z y)) h
  | succ d ih =>
    have t : b^(q+1) < k := by
      rw [Nat.pow_succ']
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) h
    obtain ⟨x,i,j⟩ := large o cl ok s t
    have u := ih (C:=pin C x) (fun _ v => ok _ v.1) (shrink s i)
    have := fewer (X:=X) ok x D
    rw [show d+1+(q+1)=d+(q+1)+1 by omega,Nat.mul_succ]
    omega

theorem bound (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d (q+1) k)
    (hb : 0 < b) (h : b*(b+1)^q < k) : (b+1)^d*k ≤ num Ω C := by
  induction d generalizing C X with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact (many o).mp (FaceFront.rows s)
  | succ d ih =>
    have z := pay Ω s (fun x i => ih (C:=pin C x) (fun _ v => ok _ v.1) (shrink s i))
    have e := Nat.le_trans (Nat.mul_le_mul_right _ (points o cl ok s hb h)) z
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d+1+(q+1))
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) e

theorem flag (g : Ground D) (her : hereditary P) (w : bounded D 2 P)
    (i : ∃ T, P T) : ColorLayer.pairwise P := by
  intro A t
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,r,u,n⟩ := w A bad
  obtain ⟨T,v⟩ := i
  have z : ∃ x, B x := by
    apply Classical.byContradiction; intro q
    exact n (her _ _ (fun _ a => (q ⟨_,a⟩).elim) v)
  obtain ⟨x,a⟩ := z
  by_cases h : ∃ y, B y ∧ y ≠ x
  · obtain ⟨y,j,e⟩ := h
    obtain ⟨U,f,l,b⟩ := t x y (u _ a) (u _ j)
    have eq : FaceSides.pair x y=B := by
      have p : sub (FaceSides.pair x y) B := fun _ k =>
        (FaceSides.inside.mp k).elim (fun d => d.symm ▸ a) (fun d => d.symm ▸ j)
      have := Mass.mono D (fun m _ => p m)
      exact same g p (by rw [FaceSides.twins g e.symm] at *; omega)
    rw [←eq] at n
    exact n (her _ _ (fun _ k => (FaceSides.inside.mp k).elim
      (fun d => d.symm ▸ l) (fun d => d.symm ▸ b)) f)
  obtain ⟨U,f,l,_⟩ := t x x (u _ a) (u _ a)
  exact n (her _ _ (fun y j =>
    (show y=x from Classical.byContradiction fun d => h ⟨_,j,d⟩).symm ▸ l) f)

theorem lower (hb : 0 < b) (h : b*(b+1)^q < k) (d : Nat) :
    FaceExact.Lower 2 d (q+1) k ((b+1)^d*k) := by
  intro V D E P g her l w c
  have hk : 2 ≤ k := by
    have : 0 < b*(b+1)^q := Nat.mul_pos hb (Nat.pow_pos (Nat.succ_pos b)); omega
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨C,s,t⟩ := start g l hk (certificate.mp c)
  obtain ⟨T,v⟩ := s.sup.ne
  have cl := flag g (down her) w ⟨_,(t _ v).1.1⟩
  have z := bound o cl (fun _ i => (t _ i).1) s hb h
  exact FaceLink.count.mpr (BlockTools.mono (fun _ i => (t _ i).1) ((many o).mpr z))

theorem power (hb : 0 < b) (hp : 2 ≤ p) (d q : Nat) :
    FaceExact.Exact p 2 d (q+1) ((b+1)^(q+1)) ((b+1)^(d+(q+1))) := by
  have e (n : Nat) : FaceLayers.cost b 1 n=(b+1)^n := by
    simp [FaceLayers.cost,FaceWeight.weight,FaceBinomial.one,FaceSlice.bin,Nat.mod_one,Nat.add_comm]
  constructor
  · have t : b*(b+1)^q < (b+1)^(q+1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) (Nat.pow_pos (Nat.succ_pos _))
    rw [Nat.pow_add _ d]; exact @lower b q _ hb t d
  have z := FaceLayers.upper (a:=b) (b:=1) (q:=q+1) (by decide) hp (Nat.le_of_eq (e _).symm) d
  rwa [e] at z
end FaceBand
