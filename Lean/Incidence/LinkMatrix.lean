import TwinBirth

/- The q baseline labels are disjoint from a nonempty choice of
   activated alternatives in the complete multipartite link. -/
namespace LinkMatrix
open Online BlockTools Cone
variable {d q : Nat} {M : Matrix d} {u v : Vec d}

def selected (M : Matrix d) (u : Vec d) (j : Idx d) (i : Idx d) := u i ∧ M i j

def labels (q : Nat) (M : Matrix d) (u : Vec d) (j : Idx d) :
    Fin q ⊕ (Idx d → Prop) → Prop
  | .inl _ => True
  | .inr S => (∃ i, S i) ∧ ∀ i, S i → selected M u j i

theorem count (j : Idx d) :
    Many (q+1) (labels q M u j) ↔ ∃ i, selected M u j i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have too : Many (q+1) (fun _ : Fin q => True) := by
      refine mapMany (fun x i => x = Sum.inl i) ?_ (fun _ _ _ a b => a.trans b.symm) h
      rintro (i|S) t
      · exact ⟨i,trivial,rfl⟩
      obtain ⟨⟨a,g⟩,f⟩ := t
      exact (no ⟨a,f _ g⟩).elim
    exact Nat.not_succ_le_self q (finite _ too)
  rintro ⟨i,h⟩
  have base : Many q (fun x : Fin q ⊕ (Idx d → Prop) => ∃ b, x = Sum.inl b) :=
    ⟨Sum.inl,fun a => ⟨a,rfl⟩,fun _ _ e => Sum.inl.inj e⟩
  refine mono ?_ (addOne (.inr (fun j => j=i)) base (by simp))
  rintro _ (rfl|⟨b,rfl⟩)
  · exact ⟨⟨i,rfl⟩,by rintro _ rfl; exact h⟩
  exact trivial

theorem answer (q : Nat) :
    (∃ j, v j ∧ Many (q+1) (labels q M u j)) ↔ yes M u v := by
  simp only [count,selected]
  constructor
  · rintro ⟨j,b,i,a,h⟩
    exact ⟨i,j,a,h,b⟩
  rintro ⟨i,j,a,h,b⟩
  exact ⟨j,b,i,a,h⟩

/-- The opposite convention in the closed-rectangle reduction.
    Only zero bits are filled. A missing corner witnesses a hit. -/
theorem corner :
    (∃ j, v j ∧ ¬∀ i, M i j → ¬u i) ↔ yes M u v := by
  constructor
  · rintro ⟨j,w,h⟩
    exact Classical.byContradiction fun n => h fun i p g => n ⟨i,j,g,p,w⟩
  rintro ⟨i,j,a,h,b⟩
  exact ⟨j,b,fun n => n i h a⟩

end LinkMatrix
