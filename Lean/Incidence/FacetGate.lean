import Std

namespace FacetGate

variable {p : Nat} {A X I : Type}
abbrev Tuple (p : Nat) (A : Type) := Fin p → A

def near (a b : Tuple p A) := ∃ i, ∀ j, j ≠ i → a j = b j

theorem connected (live : Tuple p A → Prop)
    (step : ∀ a b, near a b → live a → live b)
    (a b : Tuple p A) (h : live a) : live b := by
  let mix := fun (k : Nat) (j : Fin p) => if j.val < k then b j else a j
  have go : ∀ k, k ≤ p → live (mix k) := by
    intro k
    induction k with
    | zero => intro; simpa [mix] using h
    | succ k ih =>
      intro hk
      refine step (mix k) _ ⟨⟨k, hk⟩, ?_⟩ (ih (by omega))
      intro j hj
      have ne : j.val ≠ k := fun e => hj (Fin.ext e)
      by_cases u : j.val < k
      · simp [mix,u,show j.val < k+1 by omega]
      · simp [mix,u,show ¬j.val < k+1 by omega]
  simpa [mix] using go p (Nat.le_refl p)

def below (v w : I → Nat) := ∀ i, v i ≤ w i

def monotone (R : (I → Nat) → Prop) :=
  ∀ v w, below v w → R v → R w

theorem force (part : X → Tuple p A → Prop)
    (extend : ∀ x, ∃ a, part x a)
    (joint : ∀ a b, near a b → ∃ x, part x a ∧ part x b)
    (active : X → Prop) (face : Tuple p A → Prop)
    (hole : Tuple p A) (absent : ¬face hole)
    (count : X → I → Nat) (cut : I → Nat)
    (R : (I → Nat) → Prop) (mono : monotone R) (bad : ¬R cut)
    (ok : ∀ x, active x → R (count x))
    (drop : ∀ x a, part x a → ¬(face a ∧ ∀ y, part y a → active y) →
      below (count x) cut) : ∀ x, ¬active x := by
  let live := fun a => face a ∧ ∀ y, part y a → active y
  have next : ∀ x a, part x a → active x → live a := by
    intro x a hx ha
    exact Classical.byContradiction fun no => bad (mono _ _ (drop x a hx no) (ok x ha))
  intro x hx
  obtain ⟨a,ha⟩ := extend x
  refine absent (connected live ?_ a hole (next _ _ ha hx)).1
  intro b c n l
  obtain ⟨y,hb,hc⟩ := joint b c n
  exact next _ _ hc (l.2 _ hb)

end FacetGate
