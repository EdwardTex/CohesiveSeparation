import Std

namespace BatchVisible
variable {I : Type} (P : (I → Bool) → Prop) (K : I → Prop)

def essential (i : I) :=
  ∃ x y : I → Bool, (∀ j, j ≠ i → x j = y j) ∧ P x ∧ ¬P y

def enough := ∀ x y : I → Bool, (∀ i, K i → x i = y i) → (P x ↔ P y)

theorem necessary (d : enough P K) (i : I) (h : essential P i) : K i := by
  obtain ⟨x,y,e,p,n⟩ := h
  apply Classical.byContradiction
  intro a
  exact n ((d x y (fun j k => e j (by intro r; subst j; contradiction))).mp p)

theorem walk (h : ∀ i, essential P i → K i) (xs : List I)
    (x y : I → Bool) (e : ∀ i, K i → x i = y i)
    (f : ∀ i, i ∉ xs → x i = y i) : P x ↔ P y := by
  classical
  induction xs generalizing x with
  | nil =>
    have r := funext (fun i => f i (by simp))
    rw [r]
  | cons i tail ih =>
    let z (j : I) := if j = i then y j else x j
    have m : ∀ j, j ≠ i → x j = z j := by
      intro j n
      simp [z,n]
    have eq : P x ↔ P z := by
      by_cases t : K i
      · have l : x = z := by
          funext j
          by_cases r : j = i
          · subst j
            simpa [z] using e i t
          · exact m j r
        exact iff_of_eq (congrArg P l)
      · constructor
        · intro p
          exact Classical.byContradiction (fun n => t (h i ⟨x,z,m,p,n⟩))
        · intro p
          exact Classical.byContradiction (fun n =>
            t (h i ⟨z,x,fun j a => (m j a).symm,p,n⟩))
    apply eq.trans
    apply ih z
    · intro j k
      simp [z,e j k]
    · intro j n
      by_cases r : j = i
      · simp [z,r]
      · exact (m j r).symm.trans (f j (by simp [r,n]))

theorem criterion (univ : List I) (all : ∀ i, i ∈ univ) :
    enough P K ↔ ∀ i, essential P i → K i :=
  ⟨necessary P K,fun h x y e =>
    walk P K h univ x y e (fun i n => (n (all i)).elim)⟩

end BatchVisible
