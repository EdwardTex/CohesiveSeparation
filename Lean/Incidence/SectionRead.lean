import KnownGap

namespace SectionRead
open DeltaFamily RankJoin KnownGap
variable {V : Type} {P Q : Family V} {T : SetOf V}
    {K : List (SetOf V)} {r : Nat}

-- P is the complex on points external to the new record. Q may
-- be its reconstruction from the currently available small faces.
def agree (P Q : Family V) (r : Nat) :=
  ∀ L : List V, L.length ≤ r → (P (pts L) ↔ Q (pts L))

theorem recover (h : hereditary P) (q : hereditary Q)
    (p : rank P r) (s : rank Q r) (eq : agree P Q r) : P = Q := by
  funext S
  apply propext
  constructor
  · intro a
    exact Classical.byContradiction fun n => by
      obtain ⟨L,b,m,t⟩ := s S n
      exact t ((eq L b).mp (h _ _ m a))
  intro a
  exact Classical.byContradiction fun n => by
    obtain ⟨L,b,m,t⟩ := p S n
    exact t ((eq L b).mpr (q _ _ m a))

theorem find (h : hereditary P) (m : maximal P T)
    (sound : ∀ U ∈ K, maximal P U) (n : T ∉ K)
    (b : K.length ≤ r) (eq : agree P Q r) :
    ∃ L : List V, L.length ≤ r ∧ Q (pts L) ∧ uncovered K (pts L) := by
  obtain ⟨L,a,u,v⟩ := witness m sound n
  exact ⟨L,Nat.le_trans a b,(eq L (Nat.le_trans a b)).mp (h _ _ u m.1),v⟩

-- The last uncovered tuple must have exactly r points once
-- all shorter ones are known to be covered.
theorem last (h : hereditary P) (m : maximal P T)
    (sound : ∀ U ∈ K, maximal P U) (n : T ∉ K)
    (b : K.length ≤ r)
    (short : ∀ L : List V, L.length < r → P (pts L) → ¬uncovered K (pts L)) :
    ∃ L : List V, L.length = r ∧ P (pts L) ∧ uncovered K (pts L) := by
  obtain ⟨L,a,u,v⟩ := witness m sound n
  have e := h _ _ u m.1
  have t : ¬ L.length < r := fun lt => short L lt e v
  exact ⟨L,by omega,e,v⟩

theorem count {A : Type} {covered live : List A}
    (s : covered.Sublist live) {x : A} (m : x ∈ live) (n : x ∉ covered) :
    covered.length < live.length := by
  have b := s.length_le
  have ne : covered.length ≠ live.length := fun eq => n (by rw [s.eq_of_length eq]; exact m)
  omega

end SectionRead
