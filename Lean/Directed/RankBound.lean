import Maximal
namespace RankBound
open Layers
variable {X : Type}

-- Each object has a list of witnesses. A witness gives all its required objects.
abbrev System (X : Type) := X → List (List X)
def supported (W : System X) (S : X → Bool) (x : X) :=
  (W x).countP fun m => m.all S
def member (W : System X) (k : Nat) (x : X) :=
  ∃ S : X → Bool, S x = true ∧ ∀ y, S y = true → k ≤ supported W S y
def inward (r : X → Nat) (x : X) (m : List X) :=
  m.all (fun y => decide (r x ≤ r y))

-- Both hypotheses can be checked in the original instance, before peeling.
theorem uniform (W : System X) (r : X → Nat) (t : Nat)
    (lower : ∀ x, t ≤ (W x).length)
    (upper : ∀ x, (W x).countP (inward r x) ≤ t)
    (k : Nat) (x : X) : member W k x ↔ k ≤ t := by
  constructor
  · rintro ⟨S,s,feas⟩
    have bound : ∀ i : Nat, ∀ z, r z = i → S z = true → k ≤ t := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro z eq alive
        by_cases h : ∃ y, r y < i ∧ S y = true
        · obtain ⟨y,lt,sy⟩ := h
          exact ih _ lt y rfl sy
        apply Nat.le_trans (feas z alive)
        apply Nat.le_trans _ (upper z)
        apply countMono
        intro m ok
        apply List.all_eq_true.mpr
        intro y mem
        apply decide_eq_true
        have sy := List.all_eq_true.mp ok y mem
        have a : ¬r y < i := fun lt => h ⟨y,lt,sy⟩
        omega
    exact bound _ x rfl s
  · intro kt
    refine ⟨fun _ => true,rfl,fun y _ => ?_⟩
    have eq : supported W (fun _ => true) y = (W y).length := by
      apply List.countP_eq_length.mpr
      intro m _
      exact List.all_eq_true.mpr (fun _ _ => rfl)
    rw [eq]
    exact Nat.le_trans kt (lower y)

-- If membership and all labels are unchanged on surviving objects,
-- the changed domain is exactly the symmetric difference of the inputs.
def profile (active : X → Prop) (W : System X) (x : X) (k : Nat) :=
  active x ∧ member W k x
theorem changed (W Z : System X) (r u : X → Nat) (t : Nat)
    (lw : ∀ x, t ≤ (W x).length) (hw : ∀ x, (W x).countP (inward r x) ≤ t)
    (lz : ∀ x, t ≤ (Z x).length) (hz : ∀ x, (Z x).countP (inward u x) ≤ t)
    (A B : X → Prop) (x : X) :
    (¬∀ k, profile A W x k ↔ profile B Z x k) ↔ ¬(A x ↔ B x) := by
  apply not_congr
  simp only [profile, uniform W r t lw hw, uniform Z u t lz hz]
  constructor
  · intro e; simpa using e 0
  · intro e k; rw [e]

#print axioms uniform
#print axioms changed
end RankBound
