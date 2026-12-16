import Std
namespace ArcOffset
variable {I : Type} {X Y : I → Prop} {a b i j u v : Nat}

theorem isolate (s : i+j = a+b) (x : i ≤ a) (y : j ≤ b) : i = a ∧ j = b := by
  omega

theorem shield (x : i ≤ a) (y : j ≤ b) (n : ¬(i = a ∧ j = b)) :
    (i ≤ a-1 ∧ j ≤ b) ∨ (i ≤ a ∧ j ≤ b-1) := by omega

theorem offset (enough : u ≤ a) : a ≤ a-u+v ↔ u ≤ v := by omega

def restrict (J M X : I → Prop) (i : I) := M i ∨ (¬J i ∧ X i)

theorem cofactor (J : I → Prop) (f : (I → Prop) → Prop)
    (mono : ∀ P Q, (∀ i, P i → Q i) → f P → f Q) :
    f X ↔ ∃ M, (∀ i, M i → J i ∧ X i) ∧ f (restrict J M X) := by
  constructor
  · intro h
    refine ⟨fun i => J i ∧ X i,fun _ v => v,mono _ _ ?_ h⟩
    intro i v
    by_cases p : J i
    · exact Or.inl ⟨p,v⟩
    · exact Or.inr ⟨p,v⟩
  · rintro ⟨M,h,t⟩
    apply mono _ _ _ t
    intro i v
    exact v.elim (fun p => (h i p).2) And.right

end ArcOffset
