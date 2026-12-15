import BiStreamCost

namespace BiStream
open BiLoss ButterflyBlock
open scoped Classical
variable {R C : Type} {P G : Mat R C} {x y i : R} {c : C}

noncomputable def both (P : Mat R C) (w : C → Nat) (x y : R) (c : C) :=
  if P x c ∧ P y c then w c else 0

noncomputable def total (P : Mat R C) (w : C → Nat) (x y : R) (L : List C) :=
  (L.map (both P w x y)).sum

theorem correction (big : C → Bool) (w : C → Nat) (L : List C)
    (light : ∀ c, big c = false → ∀ a, G a c ↔ P a c) :
    total G w x y L + total P w x y (L.filter big) =
    total P w x y L + total G w x y (L.filter big) := by
  unfold total
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases t : big a
    · have e : both G w x y a = both P w x y a := by simp [both,light _ t]
      simp only [List.filter_cons,t,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,e]
      omega
    · simp only [List.filter_cons,t,if_true,List.map_cons,List.sum_cons]
      omega

theorem insertPrefix (w : C → Nat) (L : List C) (n : L.Nodup)
    (m : ¬P i c) (d : x ≠ y) :
    total (add P i c) w x y L = total P w x y L +
      if c ∈ L ∧ ((x=i ∧ P y c) ∨ (y=i ∧ P x c)) then w c else 0 := by
  unfold total
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨f,q⟩ := List.nodup_cons.mp n
    have u := ih q
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases t : a = c
    · subst a
      simp only [f,false_and,if_false,Nat.add_zero] at u
      rw [u]
      by_cases b : x = i <;> by_cases e : y = i <;>
        simp_all [both,add] <;> split <;> omega
    · have e : both (add P i c) w x y a = both P w x y a := by simp [both,add,t]
      rw [e,u]
      simp only [Ne.symm t,false_or,Nat.add_assoc]

theorem snapshotBudget (k : Nat) (p : 1 ≤ k) :
    heavy k * heavy k ≤ epoch k * threshold k := by
  unfold heavy epoch threshold
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right p (by decide)
end BiStream
