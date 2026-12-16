import StarSplice

namespace ArcMerge
open Cone
variable {V : Type} {G H D : V → V → Prop} {S T U : V → Prop} {a b c d : V}
  {k l : Nat}

def extra (D : V → V → Prop) (a b x y : V) := D x y ∨ (a = x ∧ b = y)
def ok (G : V → V → Prop) (S : V → Prop) (k l : Nat) :=
  ∀ x, S x → Many k (fun y => S y ∧ G y x) ∧ Many l (fun y => S y ∧ G x y)
def union (S T : V → Prop) (x : V) := S x ∨ T x

-- At a shared vertex one can also borrow the other witness's entire budget.
def paid (G D : V → V → Prop) (S T : V → Prop) (a b c d : V) :=
  (S a → (T a ∧ a ≠ c) ∨ ∃ z, T z ∧ D a z ∧ ¬(S z ∧ G a z)) ∧
  (S b → (T b ∧ b ≠ d) ∨ ∃ z, T z ∧ D z b ∧ ¬(S z ∧ G z b))

theorem side {x : V} (s : ok G S k l)
    (g₁ : ∀ x y, G x y → extra D a b x y) (g₂ : ∀ x y, H x y → extra D c d x y)
    (t : ok H T k l) (p : paid G D S T a b c d)
    (i : ∀ v, S v → U v) (j : ∀ v, T v → U v) (m : S x) :
    Many k (fun y => U y ∧ D y x) ∧ Many l (fun y => U y ∧ D x y) := by
  constructor
  · by_cases h : b = x
    · subst x
      rcases p.2 m with ⟨r,n⟩|⟨z,r,e,f⟩
      · apply BlockTools.mono _ (t _ r).1
        exact fun y u => ⟨j _ u.1,(g₂ _ _ u.2).resolve_right fun w => n w.2.symm⟩
      · apply StarSplice.pay (b := a) z (s _ m).1 ⟨j _ r,e⟩ f
        rintro y ⟨u,o⟩
        rcases g₁ _ _ o with g|g
        · exact Or.inl ⟨i _ u,g⟩
        · exact Or.inr g.1.symm
    · apply BlockTools.mono _ (s _ m).1
      exact fun y u => ⟨i _ u.1,(g₁ _ _ u.2).resolve_right fun w => h w.2⟩
  · by_cases h : a = x
    · subst x
      rcases p.1 m with ⟨r,n⟩|⟨z,r,e,f⟩
      · apply BlockTools.mono _ (t _ r).2
        exact fun y u => ⟨j _ u.1,(g₂ _ _ u.2).resolve_right fun w => n w.1.symm⟩
      · apply StarSplice.pay (b := b) z (s _ m).2 ⟨j _ r,e⟩ f
        rintro y ⟨u,o⟩
        rcases g₁ _ _ o with g|g
        · exact Or.inl ⟨i _ u,g⟩
        · exact Or.inr g.2.symm
    · apply BlockTools.mono _ (s _ m).2
      exact fun y u => ⟨i _ u.1,(g₁ _ _ u.2).resolve_right fun w => h w.1⟩

theorem merge (s : ok G S k l)
    (t : ok H T k l)
    (g₁ : ∀ x y, G x y → extra D a b x y) (g₂ : ∀ x y, H x y → extra D c d x y)
    (p : paid G D S T a b c d) (q : paid H D T S c d a b) :
    ok D (union S T) k l := by
  intro x m
  rcases m with h|h
  · exact side s g₁ g₂ t p (fun _ => Or.inl) (fun _ => Or.inr) h
  · exact side t g₂ g₁ s q (fun _ => Or.inr) (fun _ => Or.inl) h

end ArcMerge
