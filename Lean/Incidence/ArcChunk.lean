import Std
namespace ArcChunk
variable {V : Type} {S T : V → Bool} {L R : List V}

theorem fresh (eq : L.countP S = L.countP T) (diff : ∃ x ∈ L, S x ≠ T x) :
    ∃ z ∈ L, T z = true ∧ S z = false := by
  apply Classical.byContradiction
  intro h
  have inc (x) (m : x ∈ L) (t : T x = true) : S x = true := by
    cases u : S x with
    | true => rfl
    | false => exact (h ⟨x,m,t,u⟩).elim
  suffices same : ∀ x ∈ L, S x = T x by
    obtain ⟨x,m,n⟩ := diff
    exact n (same x m)
  clear diff h
  induction L with
  | nil => simp
  | cons y ys ih =>
    have k : ∀ x ∈ ys, T x = true → S x = true := fun x m => inc x (by simp [m])
    have lt := List.countP_mono_left (l := ys) k
    have one := inc y (by simp)
    simp only [List.countP_cons] at eq
    have e : S y = T y := by
      cases u : S y <;> cases v : T y <;> simp_all <;> omega
    rw [e] at eq
    intro x m
    rcases List.mem_cons.mp m with rfl|mem
    · exact e
    · exact ih (by omega) k x mem

theorem bracket (pos : V → Nat) (x : V)
    (a : L.countP S = L.countP T) (b : R.countP S = R.countP T)
    (d : ∃ y ∈ L, S y ≠ T y) (f : ∃ y ∈ R, S y ≠ T y)
    (l : ∀ y ∈ L, pos y < pos x) (r : ∀ y ∈ R, pos x < pos y) :
    ∃ u v, pos u < pos x ∧ pos x < pos v ∧
      T u = true ∧ S u = false ∧ T v = true ∧ S v = false := by
  obtain ⟨u,m,p,q⟩ := fresh a d
  obtain ⟨v,n,g,h⟩ := fresh b f
  exact ⟨u,v,l _ m,r _ n,p,q,g,h⟩

end ArcChunk
