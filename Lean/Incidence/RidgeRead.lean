import DeltaFamily

namespace RidgeRead
open DeltaFamily
variable {V T : Type} {P : Family V} {E S : SetOf V}

def complete (P : Family V) :=
  ∀ U, P U → ∃ M, maximal P M ∧ sub U M

theorem occurs (h : hereditary P) (c : complete P) (E : SetOf V) (v : V) :
    (∃ M, birth P E M ∧ M v) ↔ P (put E v) := by
  constructor
  · rintro ⟨M,b,m⟩
    obtain ⟨a,s⟩ := birthIff.mp b
    exact h _ _ (fun w g => g.elim (s w) (fun e => e.symm ▸ m)) a.1
  intro a
  obtain ⟨M,b,s⟩ := c _ a
  exact ⟨M,birthIff.mpr ⟨b,fun w g => s w (.inl g)⟩,s v (.inr rfl)⟩

theorem single (h : hereditary P) (c : complete P) (b : birth P E S)
    (one : ∀ M, birth P E M → M = S) :
    S = fun v => P (put E v) := by
  funext v
  apply propext
  rw [← occurs h c]
  exact ⟨fun hv => ⟨S,b,hv⟩,fun ⟨M,m,g⟩ => one M m ▸ g⟩

-- The record itself has no previous occurrence. Every other rank-p
-- requirement in E+v touches v by the antichain assumption.
def face (req active : Family V) (ok : Family V) : Family V :=
  fun X => ok X ∧ ∀ F, req F → sub F X → active F

theorem untouched (req base cur ok : Family V) (v : V)
    (anti : ∀ F, req F → sub F E → F = E)
    (edge : cur E) (same : ∀ F, req F → F v → (cur F ↔ base F)) :
    face req cur ok (put E v) ↔
      face req (fun F => F = E ∨ base F) ok (put E v) := by
  have touch : ∀ F, req F → sub F (put E v) → F ≠ E → F v := by
    intro F f a ne
    exact Classical.byContradiction fun no =>
      ne (anti F f (fun w b => (a w b).resolve_right (fun eq => no (eq ▸ b))))
  constructor
  · intro a
    refine ⟨a.1,fun F f g => ?_⟩
    by_cases eq : F = E
    · exact .inl eq
    exact .inr ((same F f (touch F f g eq)).mp (a.2 F f g))
  intro a
  refine ⟨a.1,fun F f g => ?_⟩
  by_cases eq : F = E
  · exact eq.symm ▸ edge
  exact (same F f (touch F f g eq)).mpr ((a.2 F f g).resolve_left eq)

theorem sign (post : T → Family V) (key : T → SetOf V) (pre : T → SetOf V)
    (h : ∀ i, hereditary (post i)) (c : ∀ i, complete (post i))
    (present : ∀ i, post i (key i)) (v : V)
    (static : (¬∃ i, key i v) → ∀ i, post i (put (key i) v) ↔ pre i v) :
    (∃ i M, birth (post i) (key i) M ∧ M v) ↔
      (∃ i, key i v) ∨ ∃ i, pre i v := by
  simp only [occurs (h _) (c _)]
  by_cases a : ∃ i, key i v
  · obtain ⟨i,t⟩ := a
    exact ⟨fun _ => .inl ⟨i,t⟩,fun _ =>
      ⟨i,h i _ _ (fun w q => q.elim id (fun eq => eq.symm ▸ t)) (present i)⟩⟩
  simp only [a, false_or, static a]

end RidgeRead
