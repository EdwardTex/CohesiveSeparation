import DeltaFamily

namespace CoupleHost
open DeltaFamily

variable {V I : Type} {part : V → I} {U H : SetOf V}

def shore (U : SetOf V) (part : V → I) (i : I) :=
  fun v => U v ∧ part v ≠ i

def options (U H : SetOf V) (part : V → I) : Family V :=
  fun A => (∃ i, sub A (shore U part i)) ∨ sub A H

-- A spanning set of eligible points must equal the one hit, since
-- changing a single coordinate would give a second allowed transversal.
theorem spanning {A : SetOf V} (full : ∀ i, ∃ x, A x ∧ part x = i)
    (only : ∀ f : I → V, (∀ i, A (f i) ∧ part (f i) = i) → ∀ i, H (f i)) :
    sub A H := by
  classical
  intro x h
  let f := fun i => if part x = i then x else Classical.choose (full i)
  have g : ∀ i, A (f i) ∧ part (f i) = i := by
    intro i
    unfold f
    split
    · exact ⟨h,by assumption⟩
    exact Classical.choose_spec (full i)
  simpa [f] using only f g (part x)

theorem classify (many : ∀ i, ∃ x, U x ∧ part x = i ∧ ¬ H x)
    (other : ∀ i : I, ∃ j, j ≠ i)
    (A : SetOf V) :
    maximal (options U H part) A ↔ (∃ i, A = shore U part i) ∨
      (A = H ∧ ∀ i, ¬sub H (shore U part i)) := by
  have sep : ∀ i j, sub (shore U part i) (shore U part j) → i = j := by
    intro i j s
    obtain ⟨x,u,p,_⟩ := many j
    exact Classical.byContradiction fun n =>
      (s x ⟨u,fun e => n (e.symm.trans p)⟩).2 p
  have side : ∀ i, ¬sub (shore U part i) H := by
    intro i s
    obtain ⟨j,n⟩ := other i
    obtain ⟨x,u,p,h⟩ := many j
    exact h (s _ ⟨u,fun e => n (p.symm.trans e)⟩)
  constructor
  · rintro ⟨c,k⟩
    rcases c with ⟨i,b⟩|b
    · exact .inl ⟨i,antisym b (k _ (.inl ⟨i,reflSub _⟩) b)⟩
    have eq := antisym b (k _ (.inr (reflSub _)) b)
    rw [eq] at k ⊢
    exact .inr ⟨rfl,fun i t => side i (k _ (.inl ⟨i,reflSub _⟩) t)⟩
  rintro (⟨i,rfl⟩|⟨rfl,n⟩)
  · refine ⟨.inl ⟨i,reflSub _⟩,?_⟩
    rintro T (⟨j,t⟩|t) b
    · exact (sep i j (comp b t)).symm ▸ t
    exact (side i (comp b t)).elim
  refine ⟨.inr (reflSub _),?_⟩
  rintro T (⟨i,t⟩|t) b
  · exact (n i (comp b t)).elim
  exact t

-- Even with many hits, a linear code permits no extra point
-- beside a full transversal.
theorem rigid {H' : Family V} {A : SetOf V} (a : sub H A)
    (exchange : ∀ y, A y → ¬H y → ∃ x, H x ∧ H' (put (drop H x) y))
    (load : ∀ x y, H x → H' (put (drop H x) y) → H y) : A = H := by
  refine antisym (fun y m => ?_) a
  exact Classical.byContradiction fun n => by
    obtain ⟨x,t,o⟩ := exchange y m n
    exact n (load x y t o)

end CoupleHost
