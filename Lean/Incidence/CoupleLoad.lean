import Std

namespace CoupleLoad
variable {X Y I : Type}

-- Non-adaptive OR buckets are exact on the promised inputs precisely
-- when their two incidence maps form a biclique cover. Singletons suffice.
def read (write : X → I → Prop) (see : Y → I → Prop)
    (S : X → Prop) (y : Y) := ∃ i, see y i ∧ ∃ x, S x ∧ write x i

theorem cover (W : X → I → Prop) (Q : Y → I → Prop) (H : X → Y → Prop) :
    (∀ x y, read W Q (fun u => u = x) y ↔ H x y) ↔
      (∀ x y, (∃ i, W x i ∧ Q y i) ↔ H x y) := by
  unfold read
  simp only [exists_eq_left]
  simp [and_comm]

theorem answer {W : X → I → Prop} {Q : Y → I → Prop} {H : X → Y → Prop}
    (h : ∀ x y, (∃ i, W x i ∧ Q y i) ↔ H x y) (S : X → Prop) (y : Y) :
    read W Q S y ↔ ∃ x, S x ∧ H x y := by
  constructor
  · rintro ⟨i,a,x,b,c⟩
    exact ⟨x,b,(h x y).mp ⟨i,c,a⟩⟩
  rintro ⟨x,a,b⟩
  obtain ⟨i,c,d⟩ := (h x y).mpr b
  exact ⟨i,d,x,a,c⟩

-- For a dense relation without a large balanced all-one rectangle,
-- count edge incidences against the total number of bucket operations.
theorem area (L : List I) (r c : I → Nat) (b : Nat)
    (thin : ∀ i ∈ L, r i ≤ b ∨ c i ≤ b) :
    (L.map (fun i => r i * c i)).sum ≤ b * ((L.map r).sum + (L.map c).sum) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have t := ih (fun j m => thin j (by simp [m]))
    have u : r i * c i ≤ b * (r i + c i) := by
      rcases thin i (by simp) with h|h
      · exact Nat.mul_le_mul h (Nat.le_add_left _ _)
      rw [Nat.mul_comm (r i)]
      exact Nat.mul_le_mul h (Nat.le_add_right _ _)
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_add_add_comm (r i),Nat.mul_add]
    exact Nat.add_le_add u t

-- A large pair of tuple families projects to two large point sets.
theorem project {U V : Type} {r : X → U → Prop} {c : Y → V → Prop}
    {A : X → Prop} {B : Y → Prop} {H : U → V → Prop}
    (rect : ∀ x, A x → ∀ y, B y → ∀ i, r x i → ∀ j, c y j → H i j)
    (i : U) (a : ∃ x, A x ∧ r x i) (j : V) (b : ∃ y, B y ∧ c y j) : H i j := by
  obtain ⟨x,m,s⟩ := a
  obtain ⟨y,n,t⟩ := b
  exact rect x m y n i s j t

end CoupleLoad
