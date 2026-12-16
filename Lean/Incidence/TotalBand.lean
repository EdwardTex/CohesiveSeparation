import RecipeCap

namespace TotalBand
open RecipeCap

-- For each colour, count events, retaining a list of distinct colour names.
variable {I : Type} {k v w : Bag I} {L : List I} {T M n : Nat}

def valid (L : List I) (k : Bag I) (T : Nat) (v : Bag I) :=
  sub k v ∧ T ≤ mass L v

def limit (L : List I) (k : Bag I) (T M : Nat) := M + (T - mass L k)

theorem minimum (h : sub k v) (z : T ≤ mass L k) : valid L k T v :=
  ⟨h,Nat.le_trans z (massLe L h)⟩

-- Below a lost colour the peers supply n events of that colour.
-- Other colours supply their own quotas, with no double counting.
theorem replace (all : ∀ i, i ∈ L) (hi : ∀ i, k i ≤ M)
    (enough : limit L k T M ≤ n) (ok : valid L k T v)
    (copies : ∀ i, v i ≤ w i ∨ n ≤ w i) : valid L k T w := by
  unfold limit at enough
  have subw : sub k w := by
    intro i
    have := hi i
    rcases copies i with h|h
    · exact Nat.le_trans (ok.1 i) h
    omega
  refine ⟨subw,?_⟩
  by_cases keep : sub v w
  · exact Nat.le_trans ok.2 (massLe L keep)
  obtain ⟨i,h⟩ := Classical.not_forall.mp keep
  have := (copies i).resolve_left h
  have u := gap L (all i) subw
  have z := hi i
  omega

-- Extra copies of a maximum-demand colour witness sharpness.
variable [DecidableEq I]

def add (k : Bag I) (a : I) (d : Nat) : Bag I :=
  fun i => if i = a then k i + d else k i

theorem unchanged {a : I} (d : Nat) (h : a ∉ L) :
    mass L (add k a d) = mass L k := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [mass,List.map_cons,List.sum_cons] at *
    rw [ih h.2]
    simp [add,Ne.symm h.1]

theorem increase {a : I} (d : Nat) (h : a ∈ L) (nd : L.Nodup) :
    mass L (add k a d) = mass L k + d := by
  induction L with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨miss,u⟩ := List.nodup_cons.mp nd
    change add k a d b + mass l (add k a d) = k b + mass l k + d
    rcases List.mem_cons.mp h with rfl|m
    · rw [unchanged d miss]
      simp [add,Nat.add_right_comm]
    rw [ih m u]
    have f : a ≠ b := by rintro rfl; contradiction
    simp [add,Ne.symm f,Nat.add_assoc]

theorem sharp (all : ∀ i, i ∈ L) (nd : L.Nodup) {a : I} (eq : k a = M)
    (low : n < limit L k T M) :
    ∃ v, valid L k T v ∧ ¬valid L k T (cap n v) := by
  let d := T - mass L k
  let z := add k a d
  have weight : mass L z = mass L k + d := increase d (all a) nd
  have paid : sub k z := by
    intro i
    simp only [z,add]
    split <;> omega
  have large : n < z a := by simpa [z,d,add,limit,eq] using low
  refine ⟨z,⟨paid,by unfold d at *; omega⟩,?_⟩
  intro ok
  have less : cap n z a ≤ n := Nat.min_le_right _ _
  have total := ok.2
  have target := ok.1 a
  have g := gap L (all a) (v:=cap n z) (w:=z) (fun _ => Nat.min_le_left _ _)
  unfold d at weight
  unfold limit at low
  omega

theorem exactLimit (all : ∀ i, i ∈ L) (nd : L.Nodup)
    (hi : ∀ i, k i ≤ M) (hit : ∃ i, k i = M) :
    (∀ v, valid L k T v → valid L k T (cap n v)) ↔ limit L k T M ≤ n := by
  constructor
  · intro keep
    obtain ⟨i,eq⟩ := hit
    apply Nat.le_of_not_gt
    intro no
    obtain ⟨z,yes,bad⟩ := sharp all nd eq no
    exact bad (keep z yes)
  intro e z ok
  apply replace all hi e ok
  intro i
  unfold cap
  omega

-- Two prescribed events consume at most one unit of surplus when both
-- have the same colour. For different colours there is no waste.
theorem slack {k₁ k₂ rest : Nat} (a : 1 ≤ k₁) (b : 1 ≤ k₂)
    (h : k₁ + k₂ + rest < T) :
    2 + (k₁-2) + k₂ + rest ≤ T ∧ 2 + (k₁-1) + (k₂-1) + rest ≤ T := by omega

end TotalBand
