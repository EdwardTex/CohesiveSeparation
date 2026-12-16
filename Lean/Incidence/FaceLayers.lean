import FaceSwaps
import FaceComplete
import FaceBinomial

namespace FaceLayers
open FaceBlocks FaceBuild FaceWeight FaceSlice
open Mass (num)
variable {a b i j h m n p q d k : Nat}

def cost (a b n : Nat) := weight a b ^ (n/b) * weight a (n%b)

theorem small (l : n < b) (a : Nat) : cost a b n=weight a n := by
  simp [cost,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]

theorem shift (p : 0 < b) (a n t : Nat) :
    cost a b (n+b*t)=weight a b^t * cost a b n := by
  simp only [cost,Nat.add_mul_div_left _ _ p,Nat.add_mul_mod_self_left]
  rw [Nat.add_comm (n/b),Nat.pow_add,Nat.mul_assoc]

theorem transfer (a : Nat) (l : i ≤ j) :
    weight a i * weight a (j+1) ≤ weight a (i+1) * weight a j := by
  have c : (a+(j+1))*(i+1) ≤ (a+(i+1))*(j+1) := by
    rw [Nat.add_mul a,Nat.add_mul a,Nat.mul_comm (j+1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < j+1) (by omega : 0 < i+1))
  have f := Nat.mul_le_mul_left (weight a i * weight a j) c
  rw [←Nat.mul_assoc, Nat.mul_assoc _ (weight a (j+1)),FaceWeight.ratio]
  conv => rhs; rw [Nat.mul_comm (j+1),←Nat.mul_assoc,Nat.mul_right_comm _ (weight a j),FaceWeight.ratio]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans f (Nat.le_of_eq (by ac_rfl)))

theorem outside {h n i j : Nat} (a : Nat) (s : h+n=i+j) (u : h ≤ i) (v : h ≤ j) :
    weight a h * weight a n ≤ weight a i * weight a j := by
  by_cases l : h=i
  · rw [l,show n=j by omega]; exact Nat.le_refl _
  by_cases r : h=j
  · rw [r,show n=i by omega,Nat.mul_comm]; exact Nat.le_refl _
  have w := transfer (j:=n-1) a (show h ≤ n-1 by omega)
  rw [show n-1+1=n by omega] at w
  exact Nat.le_trans w (outside (h:=h+1) (n:=n-1) a (by omega) (by omega) (by omega))
termination_by i-h
decreasing_by omega

theorem two (a : Nat) (hb : 0 < b) (u : i ≤ b) (v : j ≤ b) :
    cost a b (i+j) ≤ weight a i * weight a j := by
  by_cases l : i+j < b
  · have z := outside (h:=0) (n:=i+j) (i:=i) (j:=j) a (by omega) (by omega) (by omega)
    rw [small l,← Nat.one_mul (weight a _),← show weight a 0=1 by simp [weight,bin]]
    exact z
  have z := outside (h:=i+j-b) (n:=b) (i:=i) (j:=j) a (by omega) (by omega) (by omega)
  rw [show i+j=i+j-b+b*1 by omega,shift hb,Nat.pow_one]
  by_cases m : i+j-b < b
  · rw [small m,Nat.mul_comm]; exact z
  rw [show i+j-b=b by omega,show i=b by omega,show j=b by omega]
  simp [cost,Nat.div_self hb,show weight a 0=1 by simp [weight,bin]]

theorem join (a : Nat) (hb : 0 < b) (u : i ≤ b) (n : Nat) :
    cost a b (i+n) ≤ weight a i * cost a b n := by
  have l := Nat.mod_lt n hb
  have y := Nat.mod_add_div n b
  conv => lhs; rw [←y,←Nat.add_assoc,shift hb]
  conv => rhs; arg 2; rw [←y,shift hb,small l]
  rw [Nat.mul_left_comm (weight a i)]
  exact Nat.mul_le_mul_left _ (two a hb u (by omega))

theorem one (a : Nat) (h : i ≤ b) :
    Build (b+1) i (weight a i) (fun j => weight a (i-j)) := by
  have n : num (List.finRange (i+a)) (full _)=i+a := by rw [allSize,List.length_finRange]
  have z := FaceComplete.allRanks (m:=i) (w:=b+1) (U:=full _) (ground (i+a)) (by rw [n]; omega)
    (by omega) rfl
  rw [n] at z
  obtain ⟨_,D,_,l,s⟩ := z
  refine ⟨_,_,_,l,s.grd,s.ne,s.rows,s.width,?_⟩
  intro X t
  have v := capSize s X t
  unfold weight
  rw [show i-num D X+a=i+a-num D X by omega]
  exact s.capacity X t

theorem build (a : Nat) (hb : 0 < b) (n : Nat) :
    Build (b+1) n (cost a b n) (fun i => cost a b (n-i)) := by
  by_cases t : n < b
  · rw [small t,show (fun i => cost a b (n-i))=(fun i => weight a (n-i)) from
      funext (fun _ => small (by omega) a)]
    exact one a (by omega)
  let r := n-b
  have p := combine (h:=fun i => cost a b (n-i)) (one a (Nat.le_refl b)) (build a hb r) (by
    intro i j l u
    dsimp only
    rw [show n-(i+j)=(b-i)+(r-j) by dsimp [r] at *; omega]
    exact join a hb (by omega) _)
  rw [show b+r=n by dsimp [r]; omega,←Nat.pow_one (weight a b),←shift hb,
    show r+b*1=n by dsimp [r]; omega] at p
  exact p
termination_by n
decreasing_by omega

theorem upper (hb : 0 < b) (h : b+1 ≤ p) (hk : k ≤ cost a b q) (d : Nat) :
    Realized p (b+1) d (d+q) k (cost a b (d+q)) :=
  realize (build a hb _) (by omega) h (by rwa [Nat.add_sub_cancel_left])

theorem exactMultiple (hb : 0 < b) (h : b+1 ≤ p) (ha : 0 < a) (l : d+1=b*n) :
    FaceExact.Exact p (b+1) d 1 (a+1) (weight a b^n) := by
  constructor
  · intro V D E P g her cap w c
    obtain ⟨Ω,o⟩ := FaceMass.ground g
    have v := FaceSwaps.localBound g (FaceLink.down her) cap w ha (FaceLink.certificate.mp c) o
    rw [l,Nat.mul_comm b,Nat.pow_mul] at v
    exact FaceLink.count.mpr ((FaceMass.many o).mpr (FaceMean.cancelPow v hb))
  have e : cost a b 1=a+1 := by
    by_cases t : 1 < b
    · rw [small t,weight,FaceBinomial.one,Nat.add_comm]
    rw [show b=1 by omega]; simp [cost,weight,FaceBinomial.one,bin,Nat.add_comm]
  have z := upper hb h (Nat.le_of_eq e.symm) d
  rw [l,show b*n=0+b*n by omega,shift hb,small hb] at z
  simpa [weight,bin,l] using z
end FaceLayers
