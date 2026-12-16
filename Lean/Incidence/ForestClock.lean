import MenuShift

namespace ForestClock
open MenuShift

-- One bit of the old table switches between two private dependencies.
def gate (x t a b : Bool) := (t && a) || (x && (t || b))

theorem left (t a b : Bool) : gate false t a b = (t && a) := by
  cases t <;> cases a <;> cases b <;> decide

theorem right (t a b : Bool) : gate true t a b = (t || b) := by
  cases t <;> cases a <;> cases b <;> decide

theorem sensitive (x : Bool) :
    gate false true false false ≠ gate true true false false ∧
    gate x false true false ≠ gate x true true false ∧
    gate false true false x ≠ gate false true true x ∧
    gate true false x false ≠ gate true false x true := by
  cases x <;> decide

theorem fresh {n : Nat} (paid : List Nat) (lt : paid.length < n) :
    ∃ i, i < n ∧ i ∉ paid := by
  obtain ⟨ys,_,_,h,g⟩ := MenuShift.remove (List.range n) paid List.nodup_range
  rw [List.length_range] at h
  cases ys with
  | nil => simp at h; omega
  | cons i is =>
    have p := g i (by simp)
    exact ⟨i,List.mem_range.mp p.1,p.2⟩

-- Check the two residual budgets separately. 'early' also includes
-- address probes and wasted guesses, so it is not implicitly set to k.
theorem account {early address paid data payload last k : Nat}
    (a : paid ≤ address) (b : paid + data ≤ early)
    (guard : address - paid + payload ≤ last)
    (plan : early + last ≤ address + payload + k) :
    data ≤ k ∧ early + (address - paid + (payload+k+1-data)) >
      address + payload + k := by omega

variable {X Y I J : Type} {M : Menu X I} {N : Menu Y J}
  {P : X → Prop} {Q : Y → Prop} {k b d e r : Nat} {U : X → Prop} {V : Y → Prop}

-- A relation on *prefixes*, not a choice of witnesses made at a leaf.
-- The projected batch i must be chosen before any source reply x.
structure Replay (M : Menu X I) (N : Menu Y J) (P : X → Prop) (Q : Y → Prop)
    (k b : Nat) where
  inv : Nat → Nat → Nat → (X → Prop) → (Y → Prop) → Prop
  refl : ∀ i x, M.same i x x
  pending : ∀ r d e U V, inv r d e U V → ¬flat Q V
  step : ∀ r d e U V, inv (r+1) d e U V → ∀ j, e + N.cost j ≤ b →
    ∃ i, ∀ x, U x → ∃ y, V y ∧
      inv r (d+M.cost i) (e+N.cost j) (fun z => U z ∧ M.same i x z)
        (fun w => V w ∧ N.same j y w)
  guard : ∀ d e U V, inv 0 d e U V → ∀ j, e + N.cost j ≤ b →
    (∀ y, V y → flat Q (fun w => V w ∧ N.same j y w)) → d ≤ k
  challenge : ∀ d e U V, inv 0 d e U V → ¬flat P U → ∀ j, e + N.cost j ≤ b →
    ¬(∀ y, V y → flat Q (fun w => V w ∧ N.same j y w))

theorem project (c : Replay M N P Q k b) (state : c.inv r d e U V)
    (nonempty : ∃ x, U x) (within : e ≤ b)
    (plan : decideIn N Q (r+1) (b-e) V) :
    d ≤ k ∧ decideIn M P r (k-d) U := by
  induction r generalizing d e U V with
  | zero =>
    rcases plan with f|⟨j,h,z⟩
    · exact (c.pending _ _ _ _ _ state f).elim
    exact ⟨c.guard _ _ _ _ state j (by omega) z,
      Classical.byContradiction (fun n => c.challenge _ _ _ _ state n j (by omega) z)⟩
  | succ r ih =>
    rcases plan with f|⟨j,h,z⟩
    · exact (c.pending _ _ _ _ _ state f).elim
    obtain ⟨i,s⟩ := c.step _ _ _ _ _ state j (by omega)
    have child : ∀ x, U x → d + M.cost i ≤ k ∧
        decideIn M P r (k-d-M.cost i) (fun w => U w ∧ M.same i x w) := by
      intro x m
      obtain ⟨y,t,next⟩ := s x m
      have p := z y t
      rw [Nat.sub_sub] at p
      rw [Nat.sub_sub]
      exact ih next ⟨x,m,c.refl i x⟩ (by omega) p
    obtain ⟨x,m⟩ := nonempty
    have h₁ := (child x m).1
    exact ⟨by omega, Or.inr ⟨i,by omega,fun w l => (child w l).2⟩⟩

end ForestClock
