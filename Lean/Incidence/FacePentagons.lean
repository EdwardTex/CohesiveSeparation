import FaceProfileCore
import FaceRowCheck

namespace FacePentagons
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBlocks FaceBuild Cone
open Mass (num)
variable {g m n i j d k a p : Nat}

def need (g n : Nat) := if n ≤ g then 2^n else 5*2^(n-2)

theorem scale (h : 0 < g) (n : Nat) :
    4*need g n = (if n ≤ g then 4 else 5)*2^n := by
  unfold need
  split
  · rfl
  rw [show n=n-2+2 by omega] -- simplify the resulting truncated subtraction
  rw [Nat.add_sub_cancel,Nat.pow_add]
  omega

def edge (i x : Fin 5) : Bool := x==i || x.val==(i.val+1)%5

set_option maxRecDepth 8192 in
theorem pentagon : Build 2 2 5 (fun i => need 1 (2-i)) := by
  let D := List.finRange 5
  let R := D.map fun i x => edge i x=true
  have g : Ground D := ground _
  refine ⟨Fin 5,D,R,by simp [R,D], FaceRowCheck.shape edge (by decide) (by decide +kernel) ?_⟩
  let H := fun (x i : Fin 5) => !(edge i x)
  have e : FaceBlocks.faces R = FaceRing.avoids (fun x i => H x i=true) := by
    funext X; apply propext
    constructor
    · rintro ⟨_,u,v⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
      exact ⟨i,fun x j => by simpa [FaceRing.row,H] using v x j⟩
    rintro ⟨i,v⟩
    exact ⟨_,List.mem_map.mpr ⟨i,g.all _,rfl⟩,fun x j => by simpa [FaceRing.row,H] using v x j⟩
  change bounded D 2 (FaceBlocks.faces R)
  rw [e]
  exact FaceCycles.sound g g (H:=H) (by decide +kernel)

theorem append (hg : 0 < g) (n : Nat) (t : i ≤ 2) :
    need (g+1) (n+i) ≤ need g n * need 1 i := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [←Nat.mul_assoc,scale (by omega : 0 < g+1),scale hg,Nat.pow_add]
  have e : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases e with rfl|rfl|rfl <;>
    simp only [need, Nat.pow_zero,Nat.pow_one,Nat.mul_one] <;>
    (repeat' split) <;> omega

theorem cycles (hg : 0 < g) :
    Build 2 (2*g) (5^g) (fun i => need g (2*g-i)) := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases u : g=0
    · subst g; exact pentagon
    rw [Nat.mul_succ,Nat.pow_succ]
    apply combine (ih (by omega)) pentagon
    intro i j hi hj
    rw [show 2*g+2-(i+j)=(2*g-i)+(2-j) by omega]
    exact append (by omega) _ (by omega)

theorem free (hg : 0 < g) (n : Nat) : need g (n+1) ≤ need g n*3 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [←Nat.mul_assoc,scale hg,scale hg,Nat.pow_succ]
  (repeat' split) <;> omega

theorem build (hg : 0 < g) (a : Nat) :
    Build 2 (2*g+a) (5^g*3^a) (fun i => need g (2*g+a-i)) := by
  induction a with
  | zero => simpa using cycles hg
  | succ a ih =>
    rw [←Nat.add_assoc,Nat.pow_succ,←Nat.mul_assoc]
    have u := FaceLayers.one 2 (b:=1) (i:=1) (by decide)
    change Build 2 1 3 _ at u
    apply combine ih u
    intro i j hi hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rw [show 2*g+a+1-(i+0)=2*g+a-i+1 by omega]
      exact free hg _
    rw [Nat.add_sub_add_right]
    change _ ≤ _*1
    rw [Nat.mul_one]; exact Nat.le_refl _

theorem upper (hp : 2 ≤ p) (t a : Nat) (hk : k ≤ 5*2^t) :
    Realized p 2 (t+a) (t+a+(t+2)) k (5^(t+1)*3^a) := by
  have h := build (g:=t+1) (by omega) a
  rw [show 2*(t+1)+a=t+a+(t+2) by omega] at h
  apply realize h (by decide) hp
  rw [Nat.add_sub_cancel_left,need,if_neg (by omega),Nat.add_sub_cancel]
  exact hk

theorem part {V : Type} {P : Family V} {D : List V} {E : SetOf V}
    {r s t : Nat} (her : hereditary P) (gr : Ground D) (rs : r ≤ s)
    (cap : top P D s) (parts : coordinates P D r s (5*2^t)) (gap : s-r=t+2)
    (le : num D E ≤ r) (u : gain P D E r s (5*2^t)) :
    Many (3^(r-num D E)*(5*2^t)) (birth P E) := by
  apply transversal (n:=2) her gr rs cap parts _ le u
  rw [gap,Nat.pow_add]
  have := Nat.pow_pos (by decide : 0 < 2) (n:=t)
  omega

theorem ratio (t a : Nat) :
    (5^(t+1)*3^a)*6^t = (3^(t+a)*(5*2^t))*5^t := by
  rw [show 6=3*2 by decide,Nat.mul_pow,Nat.pow_succ,Nat.pow_add]
  ac_rfl
end FacePentagons
