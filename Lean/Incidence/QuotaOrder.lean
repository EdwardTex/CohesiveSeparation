import QuotaBirth

namespace QuotaOrder
open QuotaBirth
variable {I : Type} {X Y : I → Prop} {a b u v : I → Nat} {r t : Nat}

theorem top (h : valid a b) (s : ¬loose a b)
    (k : valid u v) (l : ∀ i, a i ≤ u i) (m : ∀ i, b i ≤ v i) :
    a = u ∧ b = v := by
  have pt (i) : a i = u i ∧ b i = v i := by
    have := encode h s i
    have d := k i
    have f := l i
    have g := m i
    omega
  exact ⟨funext fun i => (pt i).1,funext fun i => (pt i).2⟩

def maximal (X : I → Prop) (a b : I → Nat) (r : Nat)
    (C : (I → Nat) → (I → Nat) → Prop) :=
  live X a b r (C a b) ∧ ∀ u v t, live X u v t (C u v) →
    (∀ i, a i ≤ u i) → (∀ i, b i ≤ v i) → r ≤ t → a = u ∧ b = v ∧ r = t

variable {C : (I → Nat) → (I → Nat) → Prop}

theorem birth (d : live Y a b r (C a b)) (n : ¬live X a b r (C a b)) :
    maximal Y a b r C := by
  obtain ⟨h,_,rfl,s,_⟩ := delta.mp ⟨d,n⟩
  refine ⟨d,?_⟩
  intro u v t e l m _
  obtain ⟨rfl,rfl⟩ := top h s e.1 l m
  exact ⟨rfl,rfl,(e.2.2.1.resolve_right (fun p => s p.2)).symm⟩

theorem retain (inc : ∀ i, X i → Y i) (h : maximal X a b r C) : maximal Y a b r C := by
  obtain ⟨⟨d,c,e,f⟩,k⟩ := h
  refine ⟨⟨d,c,e,fun i => (f i).imp_right (Or.imp_right (inc i))⟩,?_⟩
  intro u v t g l m w
  by_cases old : live X u v t (C u v)
  · exact k _ _ _ old l m w
  obtain ⟨j,_,rfl,s,_⟩ := delta.mp ⟨g,old⟩
  have eq : r = 1 := by rcases e with q|q <;> omega
  subst r
  have z : ¬loose a b := by
    intro p
    have := (k a b 2 ⟨d,c,Or.inr ⟨rfl,p⟩,f⟩ (fun _ => Nat.le_refl _)
      (fun _ => Nat.le_refl _) (by decide)).2.2
    contradiction
  exact ⟨(top d z j l m).1,(top d z j l m).2,rfl⟩

end QuotaOrder
