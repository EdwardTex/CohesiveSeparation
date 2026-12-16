import Std

namespace MenuCode

variable {J A : Type} {C : (J → A) → Prop}

def safe (C : (J → A) → Prop) :=
  ∀ x y z, C x → C y → C z → (∀ i, z i = x i ∨ z i = y i) → z = x ∨ z = y

-- A reply gives both symbols at each changed coordinate.
def same (x u y v : J → A) :=
  ∀ i, (x i = u i ∧ y i = v i) ∨ (x i = y i ∧ u i = v i)

def readable (C : (J → A) → Prop) :=
  ∀ x u y v, C x → C y → C u → x ≠ u → same x u y v → u = v

theorem recover (h : safe C) : readable C := by
  intro x u y v a b c n e
  have l : x = y := by
    apply (h y u x b c a ?_).resolve_right n
    intro i
    exact (e i).elim (fun p => Or.inr p.1) (fun p => Or.inl p.1)
  subst y
  funext i
  exact (e i).elim (fun p => p.1.symm.trans p.2) And.right

theorem criterion : readable C ↔ safe C := by
  refine ⟨?_,recover⟩
  classical
  intro h x y z a b c d
  by_cases n : z = x
  · exact Or.inl n
  let v := fun i => if z i = x i then y i else x i
  have e : x = v := by
    apply h z x y v c b a n
    intro i
    by_cases t : z i = x i
    · exact Or.inl ⟨t,by simp [v,t]⟩
    · exact Or.inr ⟨(d i).resolve_left t,by simp [v,t]⟩
  right
  funext i
  by_cases t : z i = x i
  · exact t.trans (by simpa [v,t] using congrFun e i)
  · exact (d i).resolve_left t

-- The short binary construction reads all single bits and pair XORs.
def xorWord (x : J → Bool) : Sum J (J × J) → Bool
  | .inl i => x i
  | .inr (i,j) => x i ^^ x j

theorem xorSafe : safe (fun f => ∃ x : J → Bool, f = xorWord x) := by
  rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩ h
  by_cases e : z = x
  · exact Or.inl (e ▸ rfl)
  have u : ∃ i, z i ≠ x i := by
    apply Classical.byContradiction
    exact fun b => e (funext fun i => Classical.byContradiction (fun n => b ⟨i,n⟩))
  obtain ⟨i,a⟩ := u
  right
  apply congrArg xorWord
  funext j
  have t := h (.inl i)
  have s := h (.inl j)
  have p := h (.inr (i,j))
  simp only [xorWord] at t s p
  cases ei : z i <;> cases ej : z j <;> simp_all <;> grind

end MenuCode
