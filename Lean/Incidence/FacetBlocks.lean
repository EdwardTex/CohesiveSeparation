import FacetGate

namespace FacetBlocks
open FacetGate
variable {W X I A : Type} {p : Nat}

-- A blocked completion consumes one whole slice of the available
-- witness list, in every coordinate, even for a non-threshold rule.
theorem split (l : List W) (h : W → Bool) :
    (l.filter h).length + (l.filter fun w => !(h w)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : h a <;> simp [ha] <;> omega

theorem lost (l : List W) (onMask slice : W → Bool)
    (off : ∀ w, w ∈ l → slice w = true → onMask w = false) :
    (l.filter onMask).length ≤ l.length - (l.filter slice).length := by
  have h : (l.filter onMask).length + (l.filter slice).length ≤ l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      have t := ih fun w hw => off w (by simp [hw])
      have u := off a (by simp)
      cases h : onMask a <;> cases s : slice a <;> simp [h,s] at * <;> omega
  omega

theorem reject (part : X → Tuple p A → Prop)
    (extend : ∀ x, ∃ a, part x a)
    (joint : ∀ a b, near a b → ∃ x, part x a ∧ part x b)
    (active : X → Prop) (face : Tuple p A → Prop)
    (hole : Tuple p A) (absent : ¬face hole)
    (ws : X → I → List W) (onMask : W → Bool)
    (slice : Tuple p A → W → Bool) (U V : I → Nat)
    (sizes : ∀ x a, part x a → ∀ i, (ws x i).length = U i ∧
      ((ws x i).filter (slice a)).length = V i)
    (sound : ∀ x a, part x a → ∀ i w, w ∈ ws x i → slice a w = true →
      onMask w = true → face a ∧ ∀ y, part y a → active y)
    (R : (I → Nat) → Prop) (mono : monotone R)
    (bad : ¬R (fun i => U i - V i))
    (ok : ∀ x, active x → R (fun i => ((ws x i).filter onMask).length)) :
    ∀ x, ¬active x := by
  refine force part extend joint active face hole absent
    (fun x i => ((ws x i).filter onMask).length) _ R mono bad ok ?_
  intro x a hx dead i
  obtain ⟨len,sz⟩ := sizes x a hx i
  change ((ws x i).filter onMask).length ≤ U i - V i
  rw [← len, ← sz]
  apply lost
  intro w hw s
  cases h : onMask w with
  | false => rfl
  | true => exact (dead (sound x a hx i w hw s h)).elim

end FacetBlocks
