import FaceCharge

namespace FaceDouble
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceSwaps FaceReturns
open FaceAnchor (tour)
variable {G : V → V → Prop} {A B : SetOf V} {z : V}

structure Site (D : List V) (Ω : List (SetOf V)) (C : Family V) (G : V → V → Prop) (m k : Nat) : Prop where
  g : Ground D
  o : Ground Ω
  asym : ∀ x y, G x y → ¬G y x
  len : ∀ W, C W → num D W=m
  ok : ∀ W, C W → maximal (tour G) W
  sup : ∀ W, C W → ∀ x, W x → k ≤ num Ω (rows C (drop W x))

def pred (C : Family V) (X : SetOf V) (x : V) (T : SetOf V) :=
  fun W => tailRows C X x W ∧ moves C W x T

def both (Ω : List (SetOf V)) (C : Family V) (X : SetOf V) (x : V) (W : SetOf V) :=
  fun T => moves C W x T ∧ 2 ≤ num Ω (pred C X x T)

noncomputable def h (Ω : List (SetOf V)) (C : Family V) (x : V) (W : SetOf V) :=
  num Ω (rows C (drop W x))

noncomputable def score (Ω : List (SetOf V)) (C : Family V) (X : SetOf V) (x : V) (W : SetOf V) :=
  2*h Ω C x W - num Ω (both Ω C X x W)

noncomputable def pay (Ω : List (SetOf V)) (C : Family V) (X : SetOf V) (x : V) (W : SetOf V) :=
  if tailRows C X x W then score Ω C X x W else 1

noncomputable def factor (Ω : List (SetOf V)) (C : Family V) (X : SetOf V) (x : V) (W : SetOf V) :=
  if tailRows C X x W then 2*h Ω C x W * score Ω C X x W else 1

theorem two (s : Site D Ω C G m k) (X : SetOf V) (x : V) (T : SetOf V) :
    num Ω (pred C X x T) ≤ 2 := by
  have r := fiber (H:=moves C) s.g s.o s.len (fun _ _ => reflSub _) X x T
  unfold pred; rw [←r]
  exact Nat.le_trans (Mass.mono D (fun _ _ t => t.2.1))
    (FaceSwaps.width (H:=moves C) s.g FaceAnchor.down (FaceTriple.width s.g) s.ok
      (fun _ _ => reflSub _) T x)

theorem target (i : tailRows C X x W) (j : moves C W x T) :
    rows C X T ∧ ¬T x :=
  ⟨⟨j.2.2.1,fun _ u => j.2.2.2.2 _ ⟨i.1.2 _ u,fun e => i.2.2 (e ▸ u)⟩⟩,j.2.2.2.1⟩

theorem sizeMoves (s : Site D Ω C G m k) (j : C W) (i : W x) :
    num Ω (moves C W x)+1=h Ω C x W := by
  have r : moves C W x=drop (rows C (drop W x)) W := by
    refine antisym (fun _ t => ⟨⟨t.2.2.1,t.2.2.2.2⟩,fun e => t.2.2.2.1 (e.symm ▸ i)⟩) ?_
    rintro T ⟨⟨p,v⟩,n⟩
    refine ⟨j,i,p,fun e => n (FaceBranch.same s.g ?_ (by rw [s.len _ p,s.len _ j])).symm,v⟩
    intro y u
    by_cases f : y=x
    · exact f.symm ▸ e
    exact v _ ⟨u,f⟩
  rw [r]
  exact FaceRows.minus s.o ⟨j,fun _ t => t.1⟩

theorem less (Ω : List (SetOf V)) (C : Family V) (X : SetOf V) (x : V) (W : SetOf V) :
    num Ω (both Ω C X x W) ≤ h Ω C x W :=
  Mass.mono Ω (fun _ _ t => ⟨t.1.2.2.1,t.1.2.2.2.2⟩)

theorem cost (s : Site D Ω C G m k) (X : SetOf V) (x : V) :
    sum Ω (fun W => if tailRows C X x W then pay Ω C X x W else 0) ≤ 2*num Ω (rows C X) := by
  let S := tailRows C X x
  let P := fun T => rows C X T ∧ ¬T x
  let f := fun W T => if pred C X x T W then (if 2 ≤ num Ω (pred C X x T) then 1 else 2) else 0
  have left (W) : (if tailRows C X x W then pay Ω C X x W else 0) =
      (if S W then 1 else 0)*2 + sum Ω (f W) := by
    by_cases i : S W
    · have u (T) : f W T + (if both Ω C X x W T then 1 else 0) =
          (if moves C W x T then 1 else 0)*2 := by
        by_cases a : moves C W x T <;> by_cases b : 2 ≤ num Ω (pred C X x T) <;>
          simp only [f,both,pred,show tailRows C X x W from i,a,b,true_and,false_and,and_false,if_true,if_false] <;> decide
      have v := congrArg (sum Ω) (funext u)
      rw [FaceMass.sumAdd,FaceMass.indicator,FaceMass.scale,FaceMass.indicator] at v
      have := sizeMoves s i.1.1 i.2.1
      change tailRows C X x W at i
      rw [if_pos i,if_pos (show S W from i),pay,if_pos i,score]
      omega
    have y (T) : f W T=0 := if_neg (fun t => i t.1)
    rw [if_neg i,funext y,if_neg (show ¬tailRows C X x W from i)]
    have z (L : List (SetOf V)) : sum L (fun _ => 0)=0 := by induction L <;> simp_all only [sum,Nat.zero_add]
    rw [z]
  have right (T) : (sum Ω fun W => f W T) ≤ (if P T then 1 else 0)*2 := by
    let u := if 2 ≤ num Ω (pred C X x T) then 1 else 2
    have e (W) : f W T = (if pred C X x T W then 1 else 0)*u := by
      by_cases v : pred C X x T W <;> simp only [f,v,u,if_true,if_false,Nat.one_mul,Nat.zero_mul]
    rw [funext e,FaceMass.scale,FaceMass.indicator]
    by_cases t : P T
    · rw [if_pos t]; have := two s X x T
      dsimp [u]; split <;> omega
    rw [empty Ω (A:=pred C X x T) (fun _ j => t (target j.1 j.2)),Nat.zero_mul]
    omega
  rw [funext left,FaceMass.sumAdd,FaceMass.scale,FaceMass.indicator,FaceMass.flip]
  have v := FaceMass.compare (D:=Ω) right
  have ind : sum Ω (fun x => if P x then 1 else 0)=num Ω P := by
    rw [←FaceMass.indicator]; congr 1; funext t; by_cases i : P t <;> simp only [i,if_true,if_false]
  rw [FaceMass.scale,ind] at v
  have z : num Ω S+num Ω P ≤ num Ω (rows C X) :=
    Mass.disj Ω (fun _ _ i j => j.2 i.2.1) (fun _ _ i => i.1) (fun _ _ i => i.1)
  omega
end FaceDouble
