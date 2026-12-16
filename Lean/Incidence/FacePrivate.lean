import FaceConflict

namespace FacePrivate
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceCube (compat)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X U W R : SetOf V} {x y z : V} {d m q k c b : Nat}

def onlyAt (P : Family V) (U R : SetOf V) (x : V) :=
  fun y => U y ∧ ∀ z, R z → closed P U y z → z=x

/-- A point blocked only at x can coexist with the remainder of the row. -/
theorem keeps (ok : ∀ T, C T → maximal P T) (l : fixed D C X m) (w : C W)
    (a : onlyAt P (free C X) (rest W X) x y) (r : drop W x z) :
    compat P y z := by
  obtain ⟨T,i,v⟩ := a.1.1
  by_cases h : X z
  · exact ⟨_,(ok _ i).1,v,(l _ i).1 _ h⟩
  exact Classical.byContradiction (fun t =>
    r.2 (a.2 _ ⟨r.1,h⟩ ⟨⟨⟨_,w,r.1⟩,h⟩,.inr t⟩))

theorem privateGroup (g : Ground D) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (l : fixed D C X m) (w : C W)
    (lim : limit D (num D X+m) P) (x : V) :
    group P (onlyAt P (free C X) (rest W X) x) := by
  intro y z i j t
  apply Classical.byContradiction
  intro ne
  have out (a) (v : onlyAt P (free C X) (rest W X) x a) : ¬drop W x a :=
    fun e => e.2 (v.2 a ⟨e.1,v.1.2⟩ ⟨v.1,.inl rfl⟩)
  have yy : compat P y y := by obtain ⟨_,h,p,_⟩ := t; exact ⟨_,h,p,p⟩
  have zz : compat P z z := by obtain ⟨_,h,_,p⟩ := t; exact ⟨_,h,p,p⟩
  have h : P (put (put (drop W x) y) z) := by
    apply cl
    rintro u v ((a|rfl)|rfl) ((e|rfl)|rfl)
    · exact ⟨_,(ok _ w).1,a.1,e.1⟩
    · exact FaceCube.flip (keeps ok l w i a)
    · exact FaceCube.flip (keeps ok l w j a)
    · exact keeps ok l w i e
    · exact yy
    · exact t
    · exact keeps ok l w j e
    · exact FaceCube.flip t
    exact zz
  have v := lim _ h
  rw [plus g _ (fun p => p.elim (out _ j) (Ne.symm ne)),plus g _ (out _ i)] at v
  have e := (l _ w).2
  by_cases a : W x
  · have := FaceRows.minus g a; omega
  have r : drop W x=W := antisym (fun _ h => h.1) (fun _ t => ⟨t,fun u => a (u ▸ t)⟩)
  rw [r] at v; omega

theorem transpose (D : List V) (R U : SetOf V) (P : Family V) :
    sum D (fun x => if R x then num D (closed P U x) else 0) =
    sum D (fun y => if U y then num D (closed P R y) else 0) := by
  let f := fun x y => @ite Nat (R x ∧ closed P U x y) (Classical.propDecidable _) 1 0
  have a (x) : sum D (f x) = if R x then num D (closed P U x) else 0 := by
    have r : sum D (f x) = num D (fun y => R x ∧ closed P U x y) := by
      unfold f; exact indicator _ _
    rw [r]; by_cases t : R x <;> simp [t,num,MoonBound.inside]
  have c (y) : sum D (fun x => f x y) = if U y then num D (closed P R y) else 0 := by
    have r : sum D (fun x => f x y) = num D (fun x => R x ∧ closed P U x y) := by
      unfold f; exact indicator _ _
    have eq : (fun x => R x ∧ closed P U x y) = fun x => U y ∧ closed P R y x := by
      funext x
      have sym : compat P x y ↔ compat P y x := ⟨FaceCube.flip,FaceCube.flip⟩
      simp only [closed,sym,eq_comm (a:=x) (b:=y),and_left_comm]
    rw [r,eq]; by_cases t : U y <;> simp [t,num,MoonBound.inside]
  rw [← funext a,FaceMass.flip,funext c]

theorem countExcept {A : SetOf V} (g : Ground D)
    (hit : ∀ y, U y → ∃ x, closed P R y x)
    (a : ∀ x, R x → num D (fun y => onlyAt P U R x y ∧ ¬A y) ≤ b)
    (deg : ∀ x, R x → num D (closed P U x) ≤ c) :
    num D U * 2 ≤ num D R*c + num D R*b + num D A := by
  let B := fun y => U y ∧ num D (closed P R y) ≤ 1
  have s : num D (rest B A) ≤ num D R*b := by
    apply Mass.massCover D (MoonBound.inside D R) (rest B A) (fun x y => onlyAt P U R x y ∧ ¬A y) _
      (fun x i => Nat.le_trans (Mass.mono _ (fun _ _ j => j.2)) (a _ (Mass.mem.mp i).2))
    rintro y _ ⟨⟨i,v⟩,no⟩
    obtain ⟨x,h⟩ := hit _ i
    refine ⟨_,Mass.mem.mpr ⟨g.all _,h.1⟩,⟨i,?_⟩,no⟩
    intro z t j
    by_cases e : z=x
    · exact e
    have n : ¬put (FaceBlocks.nil V) x z := fun p => p.elim False.elim e
    have u := Mass.strict (g.all z) (show closed P R y z from ⟨t,j.2⟩) n (fun _ _ q => q.elim False.elim (fun f => f.symm ▸ h))
    rw [plus g _ (fun b => b),FaceBlocks.zero] at u
    omega
  have t : sum D (fun x => if R x then num D (closed P U x) else 0) ≤ num D R*c := by
    rw [← indicator D R,← scale]
    apply FaceMass.compare
    intro x
    by_cases p : R x
    · simpa [p] using deg x p
    simp [p]
  rw [transpose] at t
  have w : num D B ≤ num D R*b + num D A := Nat.le_trans
    (Mass.union D (fun y _ i => Classical.or_iff_not_imp_right.mpr fun n => ⟨i,n⟩))
    (Nat.add_le_add s (Nat.le_refl _))
  rw [Nat.add_assoc]
  apply Nat.le_trans _ (Nat.add_le_add t w)
  rw [← indicator D B,← sumAdd,← indicator D U,← scale]
  apply FaceMass.compare
  intro x
  by_cases h : U x
  · obtain ⟨y,i⟩ := hit _ h
    have := Mass.one (g.all y) i
    by_cases z : num D (closed P R x) ≤ 1
    · simp only [if_pos h,if_pos (show B x from ⟨h,z⟩)]; omega
    simp [B,h,z]; omega
  simp [h]

theorem count (g : Ground D)
    (hit : ∀ y, U y → ∃ x, closed P R y x)
    (a : ∀ x, R x → num D (onlyAt P U R x) ≤ b)
    (deg : ∀ x, R x → num D (closed P U x) ≤ c) :
    num D U * 2 ≤ num D R*c + num D R*b := by
  have z := countExcept (A:=FaceBlocks.nil _) g hit (b:=b)
    (fun x i => Nat.le_trans (Mass.mono D (fun _ _ t => t.1)) (a _ i)) deg
  rwa [FaceBlocks.zero,Nat.add_zero] at z

theorem scarce (g : Ground D) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (l : fixed D C X m) (w : C W)
    (lim : limit D (num D X+m) P)
    (small : ∀ A, sub A (free C X) → group P A → num D A ≤ b)
    (deg : ∀ x, free C X x → num D (closed P (free C X) x) ≤ c) :
    num D (free C X)*2 ≤ m*c + m*b := by
  have e : num D (rest W X)=m := by
    have := splitSize D (l _ w).1
    have := (l _ w).2
    omega
  conv => rhs; rw [← e]
  refine count g ?_ (fun x _ => small _ (fun _ t => t.1) (privateGroup g cl ok l w lim x))
    (fun x a => deg x ⟨⟨_,w,a.1⟩,a.2⟩)
  intro y i
  obtain ⟨x,h,p⟩ := FaceConflict.hit cl ok (fun _ t => (l _ t).1) i w
  exact ⟨_,⟨p,h.1.2⟩,h.2⟩
end FacePrivate
