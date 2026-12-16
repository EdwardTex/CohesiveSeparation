import FaceDouble

namespace FaceReveal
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
open FaceDouble

theorem other (s : Site D Ω C G m k) (j : both Ω C X x W T) :
    ∃ U, pred C X x T U ∧ W ≠ U := by
  obtain ⟨A,B,p,q,n⟩ := HubTruss.pair ((many s.o).mpr j.2)
  by_cases e : W=A
  · exact ⟨B,q,e.symm ▸ n⟩
  exact ⟨A,p,e⟩

theorem mono (Ω : List (SetOf V)) (C : Family V) (X : SetOf V) (x y : V) (W : SetOf V) :
    sub (both Ω C (put X y) x W) (both Ω C X x W) :=
  fun _ t => ⟨t.1,Nat.le_trans t.2 (Mass.mono Ω (fun _ _ r =>
    ⟨⟨⟨r.1.1.1,fun _ u => r.1.1.2 _ (.inl u)⟩,r.1.2.1,fun i => r.1.2.2 (.inl i)⟩,r.2⟩))⟩

theorem lost (s : Site D Ω C G m k) (i : tailRows C X x W) (j : both Ω C X x W T) :
    ∃ y, rest (drop W x) X y ∧ ¬both Ω C (put X y) x W T := by
  obtain ⟨U,u,n⟩ := other s j
  have ex : ∃ y, W y ∧ ¬U y := by
    apply Classical.byContradiction
    intro no
    exact n (FaceBranch.same s.g (fun _ t => Classical.byContradiction fun q => no ⟨_,t,q⟩)
      (by rw [s.len W i.1.1,s.len U u.1.1.1]))
  obtain ⟨y,a,b⟩ := ex
  refine ⟨y,⟨⟨a,fun e => b (e.symm ▸ u.1.2.1)⟩,fun t => b (u.1.1.2 _ t)⟩,?_⟩
  intro f
  have z := Mass.strict (s.o.all U) u
    (show ¬pred C (put X y) x T U from fun q => b (q.1.1.2 _ (.inr rfl)))
    (fun _ _ r => ⟨⟨⟨r.1.1.1,fun _ v => r.1.1.2 _ (.inl v)⟩,
      r.1.2.1,fun v => r.1.2.2 (.inl v)⟩,r.2⟩)
  have := two s X x T
  have := f.2
  omega

theorem reveal (s : Site D Ω C G m k) (i : tailRows C X x W) :
    ∃ f : V → Nat,
      2*h Ω C x W ≤ score Ω C X x W + sum (MoonBound.inside D (rest (drop W x) X)) f ∧
      ∀ y, score Ω C (put X y) x W=score Ω C X x W + f y := by
  let P := both Ω C X x W
  let Q := fun y => both Ω C (put X y) x W
  let L := MoonBound.inside D (rest (drop W x) X)
  let f := fun y => num Ω (rest P (Q y))
  have t : num Ω P ≤ sum L f := by
    let a := fun y T => if rest P (Q y) T then 1 else 0
    have eq (y) : f y=sum Ω (a y) := (FaceMass.indicator Ω (rest P (Q y))).symm
    rw [funext eq,FaceMass.flip,←FaceMass.indicator]
    apply FaceMass.compare
    intro T
    rw [show (fun y => a y T)=(fun y => if (fun y => rest P (Q y) T) y then 1 else 0) by rfl,
      FaceMass.indicator]
    by_cases j : P T
    · obtain ⟨y,p,q⟩ := lost s i j
      rw [if_pos j]
      exact Mass.one (Mass.mem.mpr ⟨s.g.all _,p⟩) ⟨j,q⟩
    rw [if_neg j]; omega
  have z : num Ω P ≤ h Ω C x W := less Ω C X x W
  refine ⟨f,by change _ ≤ 2*h Ω C x W - num Ω P + sum L f; omega,?_⟩
  intro y
  have eq : num Ω P=num Ω (Q y)+f y := splitSize Ω (mono Ω C X x y W)
  change 2*h Ω C x W-num Ω (Q y)=2*h Ω C x W-num Ω P+f y
  omega

theorem restrict (D : List V) (P : SetOf V) (f : V → Nat) :
    mul (MoonBound.inside D P) f = mul D (fun x => if P x then f x else 1) := by
  induction D with
  | nil => rfl
  | cons x L ih =>
    by_cases i : P x <;> simp [MoonBound.inside,mul,i] at ih ⊢ <;> rw [ih]

theorem charge (s : Site D Ω C G m k) :
    FaceCharge.Charges D Ω C (pay Ω C) (factor Ω C) m := by
  refine ⟨s.g,s.o,s.len,fun _ _ _ t => by simp [pay,factor,t],cost s,?_⟩
  intro X x W
  by_cases i : tailRows C X x W
  case neg =>
    have e (y) : (if X y then 1 else factor Ω C (put X y) x W)=1 := by
      have n : ¬tailRows C (put X y) x W := fun j =>
        i ⟨⟨j.1.1,fun _ v => j.1.2 _ (.inl v)⟩,j.2.1,fun v => j.2.2 (.inl v)⟩
      simp [factor,n]
    rw [funext e,ones]; simp [pay,factor,i]
  obtain ⟨f,t,j⟩ := reveal s i
  have e (y) : (if X y then 1 else factor Ω C (put X y) x W) =
      if rest (drop W x) X y then 2*h Ω C x W*(score Ω C X x W+f y) else 1 := by
    by_cases v : X y
    · simp [rest,v]
    have eq : tailRows C (put X y) x W ↔ rest (drop W x) X y := by
      refine ⟨fun r => ⟨⟨r.1.2 _ (.inr rfl),fun a => r.2.2 (.inr a.symm)⟩,v⟩,?_⟩
      exact fun r => ⟨⟨i.1.1,fun _ u => u.elim (i.1.2 _) (fun e => e.symm ▸ r.1.1)⟩,
        i.2.1,fun u => u.elim i.2.2 (Ne.symm r.1.2)⟩
    simp only [if_neg v,factor,eq,j]
  have sz := FaceRows.minus s.g i.2.1
  have u := splitSize D (A:=X) (B:=drop W x)
    (fun _ v => ⟨i.1.2 _ v,fun a => i.2.2 (a ▸ v)⟩)
  rw [s.len _ i.1.1] at sz
  rw [funext e,←restrict,factor,if_pos i,pay,if_pos i,show m-num D X=num D (rest (drop W x) X)+1 by omega]
  exact FaceRoute.token _ _ _ f t
end FaceReveal
