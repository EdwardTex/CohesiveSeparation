import Std

namespace ProbeRanks

variable {A W : Type} (read : Nat → A → Prop)
  (out : Nat → (A → W) → Prop) (rank : A → Nat)

def fixedReads :=
  ∀ i s t, (∀ a, read i a → s a = t a) → (out i s ↔ out i t)

def preview (old now : A → W) (d : Nat) (a : A) :=
  if rank a < d then now a else old a

theorem differs (fix : fixedReads read out) (s t : A → W) (i : Nat)
    (diff : ¬(out i s ↔ out i t)) : ∃ a, read i a ∧ s a ≠ t a := by
  apply Classical.byContradiction
  intro no
  exact diff (fix _ _ _ fun a r =>
    Classical.byContradiction fun h => no ⟨a,r,h⟩)

-- A false positive in the preview must be covered by a non-published write.
theorem charged (fix : fixedReads read out) (old now : A → W) (d i : Nat)
    (diff : ¬(out i now ↔ out i (preview rank old now d))) :
    ∃ a, read i a ∧ d ≤ rank a ∧ now a ≠ old a := by
  obtain ⟨a,r,h⟩ := differs read out fix _ _ _ diff
  unfold preview at h
  split at h
  · exact (h rfl).elim
  · exact ⟨a,r,Nat.le_of_not_lt (by assumption),h⟩

def column (i j : Nat) := ∃ a, read i a ∧ rank a = j

-- Along one sampled path. Its row contains just the middle rank and ranks
-- of lighter changed cells touched by this path.
def row (old : A → W) (now : Nat → A → W) (d j : Nat) :=
  j = d ∨ (d < j ∧ ∃ i a, read i a ∧ rank a = j ∧ now d a ≠ old a)

theorem hits (fix : fixedReads read out) (old : A → W) (now : Nat → A → W)
    (d i : Nat) (yes : out i (now d))
    (no : ¬out i (preview rank old (now d) d)) :
    ∃ j, row read rank old now d j ∧ column read rank i j := by
  obtain ⟨a,r,h,w⟩ := charged read out rank fix old (now d) d i (fun p => no (p.mp yes))
  refine ⟨rank a,?_,a,r,rfl⟩
  rcases Nat.eq_or_lt_of_le h with e|l
  · exact .inl e.symm
  · exact .inr ⟨l,i,a,r,rfl,w⟩

theorem diagonal (depth : ∀ i a, read i a → rank a ≤ i)
    (old : A → W) (now : Nat → A → W) {d i : Nat} (h : i < d) :
    ¬ ∃ j, row read rank old now d j ∧ column read rank i j := by
  rintro ⟨j,r,a,p,e⟩
  have := depth i a p
  rcases r with r|r <;> omega

-- The input rows may come from independent, differently timed segments.
-- After extraction only their rank sets are needed.
structure Steps (R C : Nat → Nat → Prop) (good : Nat → Prop) (h : Nat) : Prop where
  range : ∀ i, good i → 0 < i ∧ i ≤ h
  down : ∀ i k, C i k → k ≤ i
  up : ∀ i k, R i k → i ≤ k
  cover : ∀ d i, good d → d ≤ i → i ≤ h → ∃ k, R d k ∧ C i k

theorem skew {R C good h} (s : Steps R C good h) {i j : Nat}
    (a : good i) (b : good j) (l : i < j) :
    (¬∃ k, R i k ∧ C (i-1) k) ∧ (∃ k, R i k ∧ C (j-1) k) := by
  have x := s.range i a
  have y := s.range j b
  constructor
  · rintro ⟨k,r,c⟩
    have := s.up i k r
    have := s.down _ _ c
    omega
  · exact s.cover _ _ a (by omega) (by omega)

end ProbeRanks
