import StarBarrier

namespace StarLevel
open StarBarrier Cone
variable {V : Type} {G H B : V → V → Prop} {S : V → Prop} {a b q : V} {k l : Nat}

def frozen (B G : V → V → Prop) :=
  ∀ n v, member G n v ↔ member B n v

def raises (B H : V → V → Prop) (n : Nat) (S : V → Prop) :=
  good H n S ∧ ∃ q, S q ∧ ¬member B n q

def level (B : V → V → Prop) (a b : V) (k : Nat) :=
  member B k a ∧ member B k b ∧ ¬(member B (k+1) a ∧ member B (k+1) b)

theorem shrink (le : k ≤ l) (h : member G l q) : member G k q := by
  obtain ⟨T,g,t⟩ := h
  exact ⟨T,fun v m => BlockTools.weaken le (g v m),t⟩

theorem endpoints (f : frozen B G) (r : raises B (add G a b) k S) : S a ∧ S b := by
  obtain ⟨s,q,t,n⟩ := r
  apply Classical.byContradiction
  intro bad
  apply n
  apply (f _ _).mp
  refine ⟨S,?_,t⟩
  intro v m
  apply BlockTools.mono _ (s v m)
  rintro w ⟨u,e|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨u,e⟩
  · exact (bad ⟨m,u⟩).elim
  · exact (bad ⟨u,m⟩).elim

theorem drop (d : a ≠ b) (s : good (add G a b) (k+1) S) : good G k S := by
  classical
  intro v m
  apply BlockTools.mono _ (skipOne (s v m) (if v = a then b else a))
  rintro w ⟨⟨t,e|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,n⟩
  · exact ⟨t,e⟩
  · exact (n (by simp)).elim
  · exact (n (by simp [Ne.symm d])).elim

-- A minimal input set leaves the initial tables intact when any one
-- switch is withheld. Each singleton switch pins the level of the jump.
theorem pin (d : a ≠ b) (f : frozen B G)
    (r : raises B (add G a b) (k+1) S) : level B a b k := by
  have s := drop d r.1
  obtain ⟨l,u⟩ := endpoints f r
  refine ⟨(f _ _).mp ⟨_,s,l⟩,(f _ _).mp ⟨_,s,u⟩,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨U,h,p⟩ := (f _ _).mpr i
  obtain ⟨W,g,t⟩ := (f _ _).mpr j
  obtain ⟨a',q,v,n⟩ := r
  apply n
  apply (f _ _).mp
  exact (internal (union h g) (Or.inl p) (Or.inr t)).mp ⟨S,a',v⟩

theorem unique (p : level B a b k) (r : level B a b l) : k = l := by
  have u : ¬ k+1 ≤ l := fun e => p.2.2 ⟨shrink e r.1,shrink e r.2.1⟩
  have v : ¬ l+1 ≤ k := fun e => r.2.2 ⟨shrink e p.1,shrink e p.2.1⟩
  omega

theorem same {T : V → Prop} (d : a ≠ b) (f : frozen B G) (g : frozen B H)
    (s : raises B (add G a b) (k+1) S) (t : raises B (add H a b) (l+1) T) : k = l :=
  unique (pin d f s) (pin d g t)

end StarLevel
