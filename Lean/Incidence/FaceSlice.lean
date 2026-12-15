import FaceExact

/- Finite layers of the face poset. Both inequalities use the repository's
   injective counting predicate, so they also apply to predicates on sets. -/
namespace FaceSlice
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink Cone
open Mass (num)
variable {V : Type} {D : List V} {A X : SetOf V} {n j b : Nat}

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => bin n (j+1) + bin n j

theorem pos (h : j ≤ n) : 0 < bin n j := by
  induction n generalizing j with
  | zero => rw [show j=0 by omega]; decide
  | succ n ih =>
    cases j with
    | zero => exact Nat.zero_lt_one
    | succ j => rw [bin]; have := ih (j:=j) (by omega); omega

theorem mono (j : Nat) (h : b ≤ n) : bin b j ≤ bin n j := by
  induction n generalizing b with
  | zero => rw [show b=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases l : b=n+1
    · rw [l]; exact Nat.le_refl _
    have := ih (b:=b) (by omega)
    cases j with
    | zero => simp [bin]
    | succ j => rw [show bin (n+1) (j+1)=bin n (j+1)+bin n j from rfl]; omega

theorem ratio (n j : Nat) : bin (n+1) (j+1) * (j+1) = (n+1) * bin n j := by
  induction n generalizing j with
  | zero => rw [bin,bin,Nat.zero_add,Nat.one_mul]; cases j <;> simp [bin]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [bin,Nat.mul_one] at h ⊢
      omega
    | succ j =>
      rw [bin, Nat.add_mul,ih, Nat.mul_succ (bin (n+1) (j+1)),ih,
        Nat.succ_mul (n+1),bin,Nat.mul_add]
      omega

theorem diagonal (n : Nat) : bin n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Nat.mul_right_cancel (Nat.succ_pos n)
    rw [ratio,ih,Nat.mul_one,Nat.one_mul]

def layer (D : List V) (A : SetOf V) (j : Nat) : Family V :=
  fun X => sub X A ∧ num D X=j

theorem upper {P : V → Prop} {m : Nat} (h : ¬Many (m+1) P) (l : Many n P) : n ≤ m := by
  exact Nat.le_of_not_gt fun i => h (BlockTools.weaken i l)

theorem tight {P : V → Prop} (l : ¬Many (n+1) P) {Q : V → Prop}
    (i : sub Q P) (m : Many n Q) : Q=P := by
  apply antisym i
  intro y p
  apply Classical.byContradiction
  intro no
  exact l (BlockTools.mono (fun _ j => j.elim (fun e => e.symm ▸ p) (i _))
    (BlockTools.addOne y m no))

theorem take (g : Ground D) (A : SetOf V) (j : Nat) :
    Many (bin (num D A) j) (layer D A j) ∧
    ∃ L : List (SetOf V), L.length ≤ bin (num D A) j ∧ ∀ X, layer D A j X → X ∈ L := by
  cases j with
  | zero =>
    have e : layer D A 0 (FaceBlocks.nil _) := ⟨fun _ t => t.elim,FaceBlocks.zero _⟩
    rw [bin]
    refine ⟨⟨fun _ => _,fun _ => e,fun _ _ _ => by omega⟩,[FaceBlocks.nil _],by simp,?_⟩
    intro X p
    exact List.mem_singleton.mpr (same g (fun _ a => False.elim a) (e.2.trans p.2.symm)).symm
  | succ j =>
    by_cases z : num D A=0
    · rw [z,bin]
      refine ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,[],by simp,?_⟩
      intro X p
      have := Mass.mono D (fun x _ => p.1 x)
      have := p.2
      omega
    obtain ⟨x,i,_⟩ := gap (D:=D) (A:=FaceBlocks.nil _) (B:=A) (by rw [FaceBlocks.zero]; omega)
    have a := FaceRows.minus g i
    obtain ⟨l,L,b,u⟩ := take g (drop A x) (j+1)
    obtain ⟨r,R,c,v⟩ := take g (drop A x) j
    have inj (U W) (s : layer D (drop A x) j U) (t : layer D (drop A x) j W)
        (h : put U x=put W x) : U=W := by
      have f (Y) (q : layer D (drop A x) j Y) : drop (put Y x) x=Y :=
        antisym (fun _ p => p.1.resolve_right p.2) (fun _ p => ⟨.inl p,(q.1 _ p).2⟩)
      exact (f U s).symm.trans ((congrArg (fun Y => drop Y x) h).trans (f W t))
    have lift : Many (bin (num D (drop A x)) j) (fun Y => layer D A (j+1) Y ∧ Y x) := by
      apply mapMany (fun U Y => layer D (drop A x) j U ∧ put U x=Y) _ _ r
      · intro U t
        exact ⟨put U x,⟨⟨fun _ p => p.elim (fun j => (t.1 _ j).1) (fun e => e.symm ▸ i),
          by rw [plus g _ (fun o => (t.1 _ o).2 rfl),t.2]⟩,.inr rfl⟩,t,rfl⟩
      exact fun _ _ _ p q => inj _ _ p.1 q.1 (p.2.trans q.2.symm)
    rw [← a,bin]
    refine ⟨FaceCube.join l lift (fun _ p q => (p.1 _ q.2).2 rfl)
      (fun _ p => ⟨fun _ j => (p.1 _ j).1,p.2⟩) (fun _ p => p.1),
      L++R.map (fun U => put U x),by simp only [List.length_append,List.length_map]; omega,?_⟩
    rintro X ⟨s,t⟩
    apply List.mem_append.mpr
    by_cases p : X x
    · have e := FaceRows.minus g p
      exact .inr (List.mem_map.mpr ⟨_,v (drop X x) ⟨fun _ j => ⟨s _ j.1,j.2⟩,by omega⟩,
        same g (fun _ j => j.elim And.left (fun h => h.symm ▸ p))
          (by rw [plus g _ (fun h => h.2 rfl),e])⟩)
    exact .inl (u X ⟨fun _ j => ⟨s _ j,fun e => p (e ▸ j)⟩,t⟩)
termination_by num D A
decreasing_by all_goals omega

theorem count (g : Ground D) (A : SetOf V) (j : Nat) :
    UniformChange.size (bin (num D A) j) (layer D A j) := by
  obtain ⟨m,L,l,a⟩ := take g A j
  exact ⟨m,fun t => by have := BlockTools.bound t a; omega⟩
end FaceSlice
