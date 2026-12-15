import FaceFacetGrowth

namespace FaceSelect
open DeltaFamily FaceCount FaceMass
open Mass (num)
open scoped Classical
variable {V W : Type} {D : List V} {E : List W} {A : SetOf V} {B : SetOf W}
  {j q m n : Nat}

theorem rectangle (D : List V) (E : List W) (A : SetOf V) (B : SetOf W)
    (R : V → W → Prop)
    (lo : ∀ x, A x → m ≤ num E (fun y => B y ∧ R x y))
    (hi : ∀ y, B y → num D (fun x => A x ∧ R x y) ≤ n) :
    num D A*m ≤ num E B*n := by
  let f := fun x y => @ite Nat (A x ∧ B y ∧ R x y) (Classical.propDecidable _) 1 0
  have u (x) : (if A x then 1 else 0)*m ≤ sum E (f x) := by
    rw [show sum E (f x)=num E (fun y => A x ∧ B y ∧ R x y) from indicator _ _]
    by_cases h : A x
    · simpa [h] using lo x h
    simp [h]
  have v (y) : sum D (fun x => f x y) ≤ (if B y then 1 else 0)*n := by
    rw [show sum D (fun x => f x y)=num D (fun x => A x ∧ B y ∧ R x y) from indicator _ _]
    by_cases h : B y
    · simpa [h] using hi y h
    simp [h,num,MoonBound.inside]
  have a := FaceMass.compare (D:=D) u
  have b := FaceMass.compare (D:=E) v
  rw [scale,indicator,FaceMass.flip] at a
  rw [scale,indicator] at b
  exact Nat.le_trans a b

theorem independent (g : Ground D) (R : V → V → Prop)
    (out : ∀ x y z, R x y → R x z → y=z) (loop : ∀ x, ¬R x x)
    (h : 3*q < num D A+3) :
    ∃ S, sub S A ∧ num D S=q ∧ ∀ x y, S x → S y → ¬R x y := by
  induction q generalizing A with
  | zero => exact ⟨FaceBlocks.nil _,fun _ i => i.elim,FaceBlocks.zero _,fun _ _ i => i.elim⟩
  | succ q ih =>
    have degree (x) : num D (fun y => A y ∧ R x y) ≤ 1 := by
      by_cases e : ∃ y, R x y
      · obtain ⟨y,t⟩ := e
        exact Mass.solo g.nd (x:=y) (fun _ _ p => out _ _ _ p.2 t)
      have r : (fun y => A y ∧ R x y) = FaceBlocks.nil _ := by
        funext y; apply propext; exact ⟨fun a => e ⟨_,a.2⟩,False.elim⟩
      rw [r,FaceBlocks.zero]; omega
    have some : ∃ x, A x ∧ num D (fun y => A y ∧ R y x) ≤ 1 := by
      apply Classical.byContradiction
      intro no
      have z := rectangle D D A A (fun x y => R y x) (m:=2)
        (fun x p => Nat.lt_of_not_ge fun t => no ⟨x,p,t⟩) (fun x _ => degree x)
      omega
    obtain ⟨x,t,e⟩ := some
    let L := fun y => A y ∧ y ≠ x ∧ ¬R x y ∧ ¬R y x
    have a : sub L A := fun _ i => i.1
    have z : num D (rest A L) ≤ num D (put (FaceBlocks.nil _) x) +
        num D (fun y => A y ∧ R x y) + num D (fun y => A y ∧ R y x) := by
      let U := fun y => (y=x ∨ R x y) ∧ A y
      have r : num D U ≤ num D (put (FaceBlocks.nil _) x) + num D (fun y => A y ∧ R x y) :=
        Mass.union D fun _ _ i => i.1.imp Or.inr (fun p => ⟨i.2,p⟩)
      apply Nat.le_trans _ (Nat.add_le_add_right r _)
      apply Mass.union
      rintro y _ ⟨i,v⟩
      by_cases e : y=x ∨ R x y
      · exact .inl ⟨e,i⟩
      exact .inr ⟨i,Classical.byContradiction (fun n =>
        v ⟨i,fun j => e (.inl j),fun j => e (.inr j),n⟩)⟩
    rw [plus g _ (fun i => i),FaceBlocks.zero] at z
    have := splitSize D a
    have := degree x
    obtain ⟨S,j,n,r⟩ := ih (A:=L) (by omega)
    refine ⟨put S x,fun _ i => i.elim (fun p => (j _ p).1) (fun b => b.symm ▸ t),
      by rw [plus g _ (fun i => (j _ i).2.1 rfl),n],?_⟩
    rintro y z (i|rfl) (p|rfl)
    · exact r _ _ i p
    · exact (j _ i).2.2.2
    · exact (j _ p).2.2.1
    exact loop _
end FaceSelect
