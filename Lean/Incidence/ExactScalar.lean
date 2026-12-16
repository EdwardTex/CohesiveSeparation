import Std

namespace ExactScalar
variable {I : Type}

def step (p q : I → Prop) :=
  (∀ i, p i → q i) ∧ ∀ i j, q i → ¬p i → q j → ¬p j → i = j

-- Compare two options at the last prefix without a k-response.
theorem exchange {p q r : I → Prop} {k : I}
    (a : step p q) (b : step p r) (h : ¬p k) (u : q k) (v : r k) : q = r := by
  funext i
  apply propext
  by_cases e : p i
  · exact ⟨fun _ => b.1 i e,fun _ => a.1 i e⟩
  exact ⟨fun t => (a.2 k i u h t e) ▸ v, fun t => (b.2 k i v h t e) ▸ u⟩

-- f is any chain from the empty batch to all other inputs, g adds the marker.
theorem direct {f g : Nat → I → Prop} {n : Nat}
    (s : ∀ j, j < n → step (f j) (f (j+1)))
    (m : ∀ j, j ≤ n → step (f j) (g j))
    (a : ∀ j, j ≤ n → ∀ i, g 0 i → g j i)
    (d : ∀ j l, j ≤ n → l ≤ n → f j ≠ g l) :
    ∃ k, g 0 k ∧ ¬f n k := by
  have z : ∃ k, g 0 k ∧ ¬f 0 k := by
    apply Classical.byContradiction
    intro no
    apply d 0 0 (by omega) (by omega)
    funext i
    exact propext ⟨(m 0 (by omega)).1 i,fun e =>
      Classical.byContradiction (fun h => no ⟨i,e,h⟩)⟩
  obtain ⟨k,v,e⟩ := z
  refine ⟨k,v,?_⟩
  suffices h : ∀ l, l ≤ n → ¬ f l k from h n (by omega)
  intro l h
  induction l with
  | zero => exact e
  | succ j ih =>
    intro u
    exact d (j+1) j h (by omega) (exchange (s j h) (m j (by omega))
      (ih (by omega)) u (a j (by omega) _ v))

end ExactScalar
