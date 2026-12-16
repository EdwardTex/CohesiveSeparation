import ForkBound

namespace CoupleBatch

variable {R C : Type} {H : R → C → Bool}

-- If the union of a maximal matching meets every tuple and a point
-- belongs to at most delta tuples then a long list gives a large matching.
theorem packing {V X : Type} (uses : V → X → Bool)
    (points : List V) (L : List X) (p k delta b : Nat)
    (hit : ∀ x ∈ L, ∃ v ∈ points, uses v x = true)
    (cap : ∀ v ∈ points, (L.filter (uses v)).length ≤ delta)
    (bound : points.length ≤ p*b)
    (large : p*k*delta ≤ L.length) (pos : 0 < p) (d : 0 < delta) : k ≤ b := by
  have u := ForkBound.charge uses points L hit delta cap
  have v := Nat.le_trans large (Nat.le_trans u (Nat.mul_le_mul_right delta bound))
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right v d) pos

def cold (H : R → C → Bool) (S : List R) (c : C) :=
  !(S.any (fun a => H a c))

theorem misses (A B : List R) (c : C)
    (sep : ∀ a ∈ A, a ∉ B)
    (single : ∀ a ∈ A, ∀ b ∈ B, H a c = true → H b c = true → a = b) :
    cold H A c = true ∨ cold H B c = true := by
  by_cases u : cold H A c = true
  · exact .inl u
  by_cases v : cold H B c = true
  · exact .inr v
  simp [cold] at u v
  obtain ⟨x,m,g⟩ := u
  obtain ⟨y,n,h⟩ := v
  exact (sep x m ((single x m y n g h).symm ▸ n)).elim

theorem shortlist (A B : List R) (Q : List C) (t : Nat)
    (left : (Q.filter (cold H A)).length ≤ t)
    (right : (Q.filter (cold H B)).length ≤ t)
    (every : ∀ c ∈ Q, cold H A c = true ∨ cold H B c = true) :
    Q.length ≤ 2*t := by
  suffices sum : Q.length ≤ (Q.filter (cold H A)).length +
      (Q.filter (cold H B)).length by omega
  clear left right
  induction Q with
  | nil => simp
  | cons c Q ih =>
    have h := ih (fun y m => every y (by simp [m]))
    have e := every c (by simp)
    cases u : cold H A c <;> cases v : cold H B c <;> simp [u,v] at e ⊢ <;> omega

-- Each operation checks one chunk of columns, then in a second stage
-- handles a single old row against the surviving columns.
theorem schedule {cols threshold chunk k : Nat}
    (space : cols ≤ threshold*chunk) (cost : chunk*k ≤ threshold) :
    cols*k ≤ threshold*threshold := by
  exact Nat.le_trans (Nat.mul_le_mul_right _ space)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ cost)

end CoupleBatch
