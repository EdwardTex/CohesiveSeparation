import FaceBalance

namespace FaceConflict
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront Cone
open FaceCube (compat used)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X U W : SetOf V} {x y : V} {d m q k c b : Nat}

def closed (P : Family V) (U : SetOf V) (x : V) : SetOf V :=
  fun y => U y ∧ (x=y ∨ ¬compat P x y)

def group (P : Family V) (A : SetOf V) :=
  ∀ x y, A x → A y → compat P x y → x=y

theorem hit (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (u : ∀ T, C T → sub X T) (i : free C X x) (w : C W) :
    ∃ y, closed P (free C X) x y ∧ W y := by
  by_cases h : W x
  · exact ⟨x,⟨i,.inl rfl⟩,h⟩
  obtain ⟨T,j,t⟩ := i.1
  obtain ⟨y,p,n⟩ := FaceCube.force cl (ok _ w) ⟨_,(ok _ j).1,t⟩ h
  exact ⟨y,⟨⟨⟨_,w,p⟩,fun f => n ⟨_,(ok _ j).1,t,u _ j _ f⟩⟩,.inr n⟩,p⟩

theorem fewer (ok : ∀ T, C T → maximal P T) (x : V) (D : List V) :
    num D (free (pin C x) (put X x)) + num D (closed P (free C X) x) ≤ num D (free C X) := by
  apply Mass.disj D _ _ (fun _ _ t => t.1)
  · rintro y _ ⟨⟨T,⟨v,j⟩,t⟩,e⟩ ⟨_,h⟩
    exact h.elim (fun z => e (.inr z.symm)) (fun n => n ⟨_,(ok _ v).1,j,t⟩)
  rintro y _ ⟨⟨T,t,i⟩,e⟩
  exact ⟨⟨_,t.1,i⟩,fun l => e (.inl l)⟩

/-- The number of full rows is at most the product of closed neighborhood
    sizes paid while descending a single branch. -/
theorem paths (g : Ground D) (Ω : List (SetOf V)) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (l : fixed D C X m)
    (u : ∀ x, free C X x → num D (closed P (free C X) x) ≤ b)
    (o : Ground Ω) : num Ω C ≤ b^m := by
  induction m generalizing C X with
  | zero =>
    rw [Nat.pow_zero]
    apply Mass.solo o.nd (x:=X)
    intro T _ t
    exact (same g (l _ t).1 (by rw [(l _ t).2,Nat.add_zero])).symm
  | succ m ih =>
    by_cases e : ∃ W, C W
    · obtain ⟨W,w⟩ := e
      obtain ⟨x,j,n⟩ := gap (D:=D) (A:=X) (B:=W) (by rw [(l _ w).2]; omega)
      have i : free C X x := ⟨⟨_,w,j⟩,n⟩
      let A := closed P (free C X) x
      have h := Mass.massCover Ω (MoonBound.inside D A) C (fun y T => T y)
        (k:=b^m) (fun T _ t => by
          obtain ⟨y,a,p⟩ := hit cl ok (fun _ j => (l _ j).1) i t
          exact ⟨y,Mass.mem.mpr ⟨g.all _,a⟩,p⟩) (by
          intro y t
          have r := (Mass.mem.mp t).2.1
          apply ih (C:=pin C y) (fun _ p => ok _ p.1) (FaceMass.next g l r.2)
          have subF : sub (free (pin C y) (put X y)) (free C X) := by
            rintro z ⟨⟨T,v,p⟩,h⟩
            exact ⟨⟨_,v.1,p⟩,fun j => h (.inl j)⟩
          exact fun z b => Nat.le_trans (Mass.mono D (fun _ _ t => ⟨subF _ t.1,t.2⟩))
            (u _ (subF _ b)))
      rw [Nat.pow_succ']
      exact Nat.le_trans h (Nat.mul_le_mul_right _ (u _ i))
    have z : C=FaceBlocks.nil _ := by funext T; exact propext ⟨fun t => e ⟨T,t⟩,False.elim⟩
    rw [z,FaceBlocks.zero]; omega

theorem large (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k) (lo : b^q < k) :
    ∃ x, free C X x ∧ b < num D (closed P (free C X) x) := by
  induction d generalizing C X with
  | zero =>
    apply Classical.byContradiction
    intro no
    have f := s.len
    rw [Nat.zero_add] at f
    have hi := paths s.sup.g Ω cl ok f (b:=b)
      (fun x i => Nat.le_of_not_gt (fun t => no ⟨x,i,t⟩)) o
    have := (many o).mp (rows s)
    omega
  | succ d ih =>
    obtain ⟨W,t⟩ := s.sup.ne
    obtain ⟨x,j,n⟩ := gap (D:=D) (A:=X) (B:=W) (by rw [(s.len _ t).2]; omega)
    obtain ⟨y,v,h⟩ := ih (C:=pin C x) (fun _ a => ok _ a.1) (shrink s ⟨⟨_,t,j⟩,n⟩)
    have subF : sub (free (pin C x) (put X x)) (free C X) := by
      rintro z ⟨⟨T,p,f⟩,e⟩
      exact ⟨⟨_,p.1,f⟩,fun a => e (.inl a)⟩
    exact ⟨y,subF _ v,Nat.lt_of_lt_of_le h
      (Mass.mono D (fun _ _ t => ⟨subF _ t.1,t.2⟩))⟩

theorem vertices (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k) (lo : b^q < k) :
    d*(b+1)+q ≤ num D (free C X) := by
  induction d generalizing C X with
  | zero =>
    obtain ⟨W,t⟩ := s.sup.ne
    have h := splitSize D (s.len _ t).1
    have := (s.len _ t).2
    have l : num D (rest W X) ≤ num D (free C X) :=
      Mass.mono D (fun _ _ a => ⟨⟨_,t,a.1⟩,a.2⟩)
    omega
  | succ d ih =>
    obtain ⟨x,i,h⟩ := large o cl ok s lo
    have y := ih (C:=pin C x) (fun _ a => ok _ a.1) (shrink s i)
    have z := fewer (X:=X) ok x D
    rw [Nat.succ_mul]; omega
end FaceConflict
