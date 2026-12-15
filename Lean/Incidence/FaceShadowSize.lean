import FaceMass

namespace FaceShadowSize
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass Cone
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C B F : Family V}
  {X : SetOf V} {j n a : Nat} {x : V}

theorem pascal (j a : Nat) :
    bin (j+1+a) (j+1)*(j+1) = bin (j+1+a) j*(a+1) := by
  rw [show j+1+a=j+a+1 by omega,ratio]
  cases j with
  | zero => simp [bin]
  | succ j =>
    rw [show bin (j+1+a+1) (j+1)=bin (j+1+a) (j+1)+bin (j+1+a) j from rfl,
      Nat.add_mul _ _ (a+1), Nat.mul_comm (bin (j+1+a) (j+1)),Nat.mul_comm (bin (j+1+a) j)]
    have h := pascal j a
    rw [Nat.mul_comm _ (a+1)] at h
    rw [← h, Nat.mul_comm _ (j+1), ← Nat.add_mul,show a+1+(j+1)=j+1+a+1 by omega]
termination_by j

def shadow (D : List V) (C B : Family V) (X : SetOf V) (j : Nat) :=
  ∀ T, C T → ∀ Y, sub X Y → sub Y T → num D Y=num D X+j → B Y

/-- Integer binomial shadow inequality with an arbitrary common prefix.
    A high-degree point pays for both parts of the shadow. Otherwise we
    sum the smaller link inequalities over unpinned points. -/
theorem lower (g : Ground D) (o : Ground Ω) (a : Nat)
    (l : fixed D C X (j+1)) (b : fixed D B X j) (s : shadow D C B X j) :
    bin (j+1+a) j ≤ num Ω B ∨ num Ω C*(j+1) ≤ num Ω B*(a+1) := by
  induction j generalizing C B X with
  | zero =>
    by_cases h : ∃ W, C W
    · obtain ⟨W,u⟩ := h
      rw [bin]
      exact .inl (Mass.one (o.all _) (s _ u X (reflSub _) (l _ u).1 rfl))
    have z : num Ω C=0 := by
      have t := BlockTools.empty (enumerate o C) (fun _ p => h ⟨_,p⟩)
      omega
    exact .inr (by simp [z])
  | succ j ih =>
    have atPoint (x : V) (n : ¬X x) :=
      ih (FaceMass.next g l n) (FaceMass.next g b n)
        (fun _ p Y i t e => ⟨s _ p.1 Y (fun _ u => i _ (.inl u)) t
          (by rw [plus g _ n] at e; omega),i _ (.inr rfl)⟩)
    by_cases hi : ∃ x, ¬X x ∧ bin (j+1+a) (j+1) ≤ num Ω (pin C x)
    · obtain ⟨x,n,h⟩ := hi
      have m : bin (j+1+a) j ≤ num Ω (pin B x) := by
        rcases atPoint x n with t|t
        · exact t
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
        rw [← pascal]
        exact Nat.le_trans (Nat.mul_le_mul_right _ h) t
      have v : Many (bin (j+1+a) (j+1)) (fun T => B T ∧ ¬T x) := by
        apply mapMany (fun W T => pin C x W ∧ drop W x=T) _ _ ((many o).mpr h)
        · rintro W ⟨p,i⟩
          refine ⟨drop W x,⟨s _ p _ (fun _ q => ⟨(l _ p).1 _ q,fun e => n (e ▸ q)⟩)
            (fun _ u => u.1) ?_, fun t => t.2 rfl⟩,⟨p,i⟩,rfl⟩
          have := FaceRows.minus g i
          have := (l _ p).2
          omega
        rintro U W _ ⟨u,rfl⟩ ⟨w,e⟩
        funext y
        by_cases f : y=x
        · subst y; exact propext (iff_of_true u.2 w.2)
        simpa [drop,f] using congrFun e.symm y
      left
      rw [show j+1+1+a=j+1+a+1 by omega,bin]
      exact (many o).mp (FaceCube.join v ((many o).mpr m)
        (fun _ u w => u.2 w.2) (fun _ u => u.1) (fun _ u => u.1))
    right
    have each (x) : num Ω (step C X x)*(j+1) ≤ num Ω (step B X x)*(a+1) := by
      by_cases n : X x
      · have z : step C X x=FaceBlocks.nil _ := by funext Y; simp [FaceMass.step,FaceBlocks.nil,n]
        rw [z, FaceBlocks.zero,Nat.zero_mul]; omega
      have e (P : Family V) : step P X x=pin P x := by funext Y; simp [FaceMass.step,pin,n]
      rw [e,e]
      rcases atPoint x n with t|t
      · have h := Nat.le_of_not_ge (fun r => hi ⟨x,n,r⟩)
        exact Nat.le_trans (Nat.mul_le_mul_right _ h)
          (by rw [pascal]; exact Nat.mul_le_mul_right _ t)
      exact t
    have v := FaceMass.compare (D:=D) each
    rw [scale,scale,balance D Ω l,balance D Ω b,Nat.mul_right_comm (num Ω B)] at v
    exact Nat.le_of_mul_le_mul_right v (Nat.succ_pos j)

def rank (D : List V) (F : Family V) (j : Nat) := fun T => F T ∧ num D T=j

theorem below (g : Ground D) (o : Ground Ω) (her : hereditary F)
    (h : bin (j+1+a) (j+1) ≤ num Ω (rank D F (j+1))) :
    bin (j+1+a) j ≤ num Ω (rank D F j) := by
  have size (n) : fixed D (rank D F n) (FaceBlocks.nil V) n :=
    fun _ t => ⟨fun _ v => v.elim,by rw [FaceBlocks.zero,Nat.zero_add]; exact t.2⟩
  have sh : shadow D (rank D F (j+1)) (rank D F j) (FaceBlocks.nil V) j :=
    fun _ t _ _ i e => ⟨her _ _ i t.1,by rw [FaceBlocks.zero,Nat.zero_add] at e; exact e⟩
  rcases lower g o a (size _) (size _) sh with t|t
  · exact t
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
  rw [← pascal]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) t

theorem profile (g : Ground D) (her : hereditary F)
    (h : Many (bin (n+a) n) (rank D F n)) (l : j ≤ n) :
    Many (bin (n+a) j) (rank D F j) := by
  induction n generalizing a with
  | zero => rwa [show j=0 by omega]
  | succ n ih =>
    by_cases z : j=n+1
    · rwa [z]
    obtain ⟨Ω,o⟩ := FaceMass.ground g
    have b := below g o her ((many o).mp h)
    rw [show n+1+a=n+(a+1) by omega] at b ⊢
    exact ih ((many o).mpr b) (by omega)
end FaceShadowSize
