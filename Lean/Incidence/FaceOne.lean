import FaceBalance
import FaceSides

namespace FaceOne
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceBlocks (nil full faces)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {H : Family V}
  {a k p q b w m : Nat}

structure Level (q a k : Nat) : Prop where
  hk : 2 ≤ k
  prev : bin (q+a-1) q < k
  cap : k ≤ bin (q+a) q

def price (q a k : Nat) := budget a q k 1

theorem round (q a k b : Nat) :
    price q a k ≤ b ↔ (1+q+a)*k ≤ b*(1+q) := by
  unfold price
  rw [budget,budget,Nat.zero_add,Nat.div_le_iff_le_mul (by omega)]
  omega

theorem fits (l : Level q a k) :
    price q a k ≤ bin (1+q+a) (1+q) := by
  rw [round,show 1+q=q+1 by omega,show q+1+a=q+a+1 by omega,ratio]
  exact Nat.mul_le_mul_left _ l.cap

theorem rows (l : Level q a k) (g : Ground D) (o : Ground Ω) (n : D.length=1+q+a) :
    ∃ H : Family V, num Ω H=price q a k ∧ (∀ W, H W → num D W=1+q) ∧
       ∀ x, k ≤ num Ω (pin H x) := by
  have z := fits l
  obtain ⟨C,_,i,s⟩ := fill o (A:=nil _) (B:=layer D (full V) (1+q)) (r:=price q a k)
    (fun _ e => e.elim) (by rw [FaceBlocks.zero]; omega)
    (by rw [cells g o,FaceBlocks.allSize,n]; exact z)
  obtain ⟨H,v,y,j⟩ := FaceBalance.smooth (k:=k) g o (fun W t => (i W t).2)
    (by rw [s,n]; exact (round _ _ _ _).mp (Nat.le_refl _))
  exact ⟨_,v.trans s,y,j⟩

def covered (H : Family V) : Family V := fun X => ∃ W, H W ∧ sub X W

theorem realize (g : Ground D) (o : Ground Ω) (h : num Ω H=b) (ne : 0 < b)
    (len : ∀ W, H W → num D W=1+q) (high : ∀ x, k ≤ num Ω (pin H x))
    (wth : bounded D w (covered H)) (hw : 1 ≤ w) (le : w ≤ p) :
    FaceBuild.Realized p w 1 (1+q) k b := by
  let R := MoonBound.inside Ω H
  have mem (T) : T ∈ R ↔ H T := ⟨fun i => (Mass.mem.mp i).2,fun t => Mass.mem.mpr ⟨o.all _,t⟩⟩
  have e : faces R=covered H := by funext X; simp [faces,FaceBlocks.fits,mem,covered]
  obtain ⟨T,t,_⟩ := gap (A:=nil _) (B:=H) (D:=Ω) (by rw [FaceBlocks.zero,h]; omega)
  apply FaceBuild.realize (f:=fun i => if i=1 then k else 0) _ hw le (by simp)
  refine ⟨_,D,R,Nat.le_of_eq h,g,⟨_,(mem _).mpr t⟩,fun _ v => len _ ((mem _).mp v),
    by rw [e]; exact wth,?_⟩
  intro X _
  split
  next nx =>
    obtain ⟨x,i,_⟩ := gap (A:=nil _) (B:=X) (D:=D) (by rw [FaceBlocks.zero,nx]; omega)
    have j : sub (put (nil V) x) X := fun _ a => a.elim False.elim (fun l => l.symm ▸ i)
    have z := same g j (by rw [FaceSides.one g,nx])
    exact BlockTools.mono (fun _ a => ⟨(mem _).mpr a.1,by
      rw [← z]; exact fun _ l => l.elim False.elim (fun f => f.symm ▸ a.2)⟩)
      ((many o).mpr (high x))
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem width (g : Ground D) (len : ∀ W, H W → num D W=m) (hw : m+1 ≤ w) :
    bounded D w (covered H) := by
  intro X bad
  by_cases v : num D X ≤ w
  · exact ⟨_,v,reflSub _,bad⟩
  obtain ⟨Z,_,i,s⟩ := fill g (A:=nil _) (B:=X) (r:=m+1)
    (fun _ t => t.elim) (by rw [FaceBlocks.zero]; omega) (by omega)
  refine ⟨Z,by omega,i,?_⟩
  rintro ⟨W,j,u⟩
  have := len _ j
  have := Mass.mono D (fun x _ => u x)
  omega

theorem pos (l : Level q a k) : 0 < price q a k := by
  have h := (round q a k _).mp (Nat.le_refl _)
  have z := Nat.mul_pos (show 0 < 1+q+a by omega) (show 0 < k by have := l.hk; omega)
  exact Nat.pos_of_ne_zero (fun e => by rw [e,Nat.zero_mul] at h; omega)

theorem exactValue (l : Level q a k) (hw : 1+q+1 ≤ w) (le : w ≤ p) :
    FaceExact.Exact p w 1 q k (price q a k) := by
  have g := FaceBlocks.ground (1+q+a)
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨H,v,len,h⟩ := rows l g o List.length_finRange
  exact ⟨FaceBinomial.lower l.prev l.hk w 1,
    realize g o v (pos l) len h (width g len hw) (by omega) le⟩
end FaceOne
