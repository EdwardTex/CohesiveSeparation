import Layers
namespace Layers
variable {V : Type}
def Sub (X Y : Rel V) := ∀ x y, X x y = true → Y x y = true
def Mono (P : Rel V → Rel V) := ∀ X Y, Sub X Y → Sub (P X) (P Y)

theorem countMono (L : List V) {p q : V → Bool} (h : ∀ z, p z = true → q z = true) :
    L.countP p ≤ L.countP q := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons z L ih =>
    rw [List.countP_cons,List.countP_cons]
    have := h z
    split <;> split <;> first | omega | contradiction | exact False.elim (by simp_all)

theorem dMono (L : List V) (c f : Nat) : Mono (dir L c f) := by
  intro X Y s x y h
  simp only [dir,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨s x y h.1, Nat.le_trans h.2.1 (countMono _ ?_), Nat.le_trans h.2.2 (countMono _ ?_)⟩
  · intro z
    simp only [Cycle,Bool.and_eq_true]
    exact fun p => ⟨s _ _ p.1,s _ _ p.2⟩
  · intro z
    simp only [Flow,Bool.or_eq_true,Bool.and_eq_true]
    rintro ((p|p)|p)
    · exact Or.inl (Or.inl ⟨s _ _ p.1,s _ _ p.2⟩)
    · exact Or.inl (Or.inr ⟨s _ _ p.1,s _ _ p.2⟩)
    · exact Or.inr ⟨s _ _ p.1,s _ _ p.2⟩

theorem uMono (L : List V) (t : Nat) : Mono (und L t) := by
  intro X Y s x y h
  simp only [und,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨s x y h.1,Nat.le_trans h.2 (countMono _ ?_)⟩
  intro z
  simp only [U,Bool.and_eq_true]
  exact fun p => ⟨s _ _ p.1,s _ _ p.2⟩

def InSome (P : Rel V → Rel V) (G : Rel V) (x y : V) :=
  ∃ H, Sub H G ∧ Sub H (P H) ∧ H x y = true

theorem stays {P : Rel V → Rel V} (mon : Mono P) {G : Rel V} {x y : V}
    (h : InSome P G x y) : survives P G x y := by
  obtain ⟨H,sub,ok,e⟩ := h
  intro r
  suffices w : Sub H (rounds P G r) from w _ _ e
  induction r with
  | zero => exact sub
  | succ r ih => exact fun u v p => mon _ _ ih u v (ok u v p)

-- Project an arbitrary directed feasible subgraph; symmetry is enforced
-- by taking either orientation, even if the lifted witness breaks symmetry.
open scoped Classical
noncomputable def project (D : Rel (V × Cohesive.C)) : Rel V :=
  fun x y => decide (∃ i j, D (x,i) (y,j) = true ∨ D (y,j) (x,i) = true)

theorem projectSym (D : Rel (V × Cohesive.C)) : Sym (project D) := by
  intro x y
  apply Bool.eq_iff_iff.mpr
  simp only [project,decide_eq_true_eq]
  constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨j,i,Or.symm h⟩

theorem adjoint (G : Rel V) (D : Rel (V × Cohesive.C)) (hs : Sym G)
    (a : Sub D (lift G)) : Sub (project D) G ∧ Sub D (lift (project D)) := by
  constructor
  · intro x y p
    obtain ⟨i,j,h|h⟩ := of_decide_eq_true p
    · exact (Bool.and_eq_true_iff.mp (a _ _ h)).1
    · rw [hs x y]; exact (Bool.and_eq_true_iff.mp (a _ _ h)).1
  · rintro ⟨x,i⟩ ⟨y,j⟩ p
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨i,j,Or.inl p⟩,(Bool.and_eq_true_iff.mp (a _ _ p)).2⟩

def InUnd (L : List V) (t : Nat) (G : Rel V) (x y : V) :=
  ∃ H, Sym H ∧ Sub H G ∧ Sub H (und L t H) ∧ H x y = true

theorem maximal {G : Rel V} (hs : Sym G) (L : List V) (x y : V)
    {i j : Cohesive.C} (a : Cohesive.arc i j = true) (c f : Nat) :
    InSome (dir (copies L) c f) (lift G) (x,i) (y,j) ↔
    InUnd L (need c f) G x y := by
  constructor
  · rintro ⟨D,sub,ok,e⟩
    obtain ⟨s,p⟩ := adjoint G D hs sub
    have w : Sub D (dir (copies L) c f (lift (project D))) :=
      fun u v q => dMono _ _ _ _ _ p u v (ok u v q)
    rw [commute (projectSym D)] at w
    have t := (adjoint _ D (symStep (projectSym D) L (need c f)) w).1
    exact ⟨project D,projectSym D,s,t,decide_eq_true ⟨i,j,Or.inl e⟩⟩
  · rintro ⟨H,sym,sub,ok,e⟩
    refine ⟨lift H,?_,?_,by simp [lift,e,a]⟩
    · intro u v q
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
      exact Bool.and_eq_true_iff.mpr ⟨sub _ _ l,r⟩
    · rw [commute sym]
      intro u v q
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp q
      exact Bool.and_eq_true_iff.mpr ⟨ok _ _ l,r⟩

#print axioms maximal
end Layers
