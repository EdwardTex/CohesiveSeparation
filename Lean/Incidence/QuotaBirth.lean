import Std

namespace QuotaBirth
variable {I : Type} {X Y : I → Prop} {a b : I → Nat} {r : Nat}

def loose (a b : I → Nat) := ∃ i, a i = 1 ∧ b i = 1
def valid (a b : I → Nat) :=
  ∀ i, 1 ≤ a i ∧ a i ≤ 2 ∧ 1 ≤ b i ∧ b i ≤ 2 ∧ (a i = 1 ∨ b i = 1)
def live (X : I → Prop) (a b : I → Nat) (r : Nat) (clauses : Prop) :=
  valid a b ∧ clauses ∧ (r = 1 ∨ (r = 2 ∧ loose a b)) ∧
  ∀ i, a i = 1 ∨ loose a b ∨ X i

theorem encode (h : valid a b) (s : ¬loose a b) (i : I) :
    (a i = 2 ∧ b i = 1) ∨ (a i = 1 ∧ b i = 2) := by
  have t := h i
  have e : ¬(a i = 1 ∧ b i = 1) := fun u => s ⟨i,u⟩
  omega

theorem delta {c : Prop} :
    (live Y a b r c ∧ ¬live X a b r c) ↔
    valid a b ∧ c ∧ r = 1 ∧ ¬loose a b ∧
    (∀ i, a i = 2 → Y i) ∧ ¬(∀ i, a i = 2 → X i) := by
  constructor
  · rintro ⟨⟨h,k,t,f⟩,n⟩
    have s : ¬loose a b := fun l => n ⟨h,k,t,fun _ => Or.inr (Or.inl l)⟩
    refine ⟨h,k,t.resolve_right (fun p => s p.2),s,?_,?_⟩
    · intro i e
      exact ((f i).resolve_left (by omega)).resolve_left s
    · intro g
      apply n
      refine ⟨h,k,t,?_⟩
      intro i
      rcases encode h s i with p|p
      · exact Or.inr (Or.inr (g i p.1))
      · exact Or.inl p.1
  · rintro ⟨h,k,rfl,s,f,n⟩
    refine ⟨⟨h,k,Or.inl rfl,?_⟩,?_⟩
    · intro i
      rcases encode h s i with p|p
      · exact Or.inr (Or.inr (f i p.1))
      · exact Or.inl p.1
    · intro l
      apply n
      intro i e
      exact ((l.2.2.2 i).resolve_left (by omega)).resolve_left s

theorem unique {u v : I → Nat} (h : valid a b) (s : ¬loose a b)
    (j : valid u v) (z : ¬loose u v)
    (same : ∀ i, a i = 2 ↔ u i = 2) : a = u ∧ b = v := by
  constructor <;> funext i <;> have := same i <;>
    have p := encode h s i <;> have q := encode j z i <;> omega

theorem guard {e x y : Nat} (p : 0 < e) (l : 0 < x) (m : 0 < y)
    (a : e ≤ if x ≤ 1 then 1 else 0)
    (b : e ≤ if y ≤ 1 then 1 else 0) : x = 1 ∧ y = 1 ∧ e = 1 := by
  split at a <;> split at b <;> omega

end QuotaBirth
