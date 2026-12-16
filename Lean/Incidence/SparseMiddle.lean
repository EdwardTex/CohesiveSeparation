import SparseStars

namespace SparseMiddle
open DeltaFamily BiBoundary BiLoss ButterflyBlock SparseStars
variable {R C : Type} {G : Mat R C} {x : R} {y : C}
  {L : SetOf R} {T : SetOf C}

def part (G : Mat R C) (x : R) (y : C) : Mat R C :=
  fun i j => G i y ∧ G x j ∧ G i j

-- Strip the two compulsory endpoints. Outside the middle, the
-- two extreme concepts can have an empty residual shore.
theorem strip (miss : ¬G x y) (h : born (add G x y) x y L T)
    (nonempty : inside x y L T) :
    closed (part G x y) (drop L x) (drop T y) := by
  obtain ⟨⟨i,li,ni⟩,⟨j,tj,nj⟩⟩ := nonempty
  constructor
  · apply antisym
    · rintro u ⟨l,n⟩ v ⟨t,m⟩
      exact ⟨(edge h.1 l h.2.2).resolve_right (fun p => n p.1),
        (edge h.1 h.2.1 t).resolve_right (fun p => m p.2),
        (edge h.1 l t).resolve_right (fun p => n p.1)⟩
    intro u a
    have g := (a j ⟨tj,nj⟩).1
    refine ⟨?_,fun e => miss (e ▸ g)⟩
    rw [h.1.1]
    intro v t
    by_cases e : v = y
    · exact .inl (e.symm ▸ g)
    exact .inl (a v ⟨t,e⟩).2.2
  apply antisym
  · rintro v ⟨t,m⟩ u ⟨l,n⟩
    exact ⟨(edge h.1 l h.2.2).resolve_right (fun p => n p.1),
      (edge h.1 h.2.1 t).resolve_right (fun p => m p.2),
      (edge h.1 l t).resolve_right (fun p => n p.1)⟩
  intro v a
  have g := (a i ⟨li,ni⟩).2.1
  refine ⟨?_,fun e => miss (e ▸ g)⟩
  rw [h.1.2]
  intro u l
  by_cases e : u = x
  · exact .inl (e.symm ▸ g)
  exact .inl (a u ⟨l,e⟩).2.2

theorem restore (h : closed (part G x y) L T)
    (l : ∃ i, L i) (t : ∃ j, T j) :
    born (add G x y) x y (put L x) (put T y) := by
  obtain ⟨i,li⟩ := l
  obtain ⟨j,tj⟩ := t
  refine ⟨⟨?_,?_⟩,.inr rfl,.inr rfl⟩
  · apply antisym
    · rintro u (p|rfl) v (q|rfl)
      · exact .inl (edge h p q).2.2
      · exact .inl (edge h p tj).1
      · exact .inl (edge h li q).2.1
      · exact .inr ⟨rfl,rfl⟩
    intro u a
    by_cases n : u = x
    · exact .inr n
    left
    rw [h.1]
    exact fun v q => ⟨(a _ (.inr rfl)).resolve_right (fun p => n p.1),
      (edge h li q).2.1,(a _ (.inl q)).resolve_right (fun p => n p.1)⟩
  apply antisym
  · rintro v (q|rfl) u (p|rfl)
    · exact .inl (edge h p q).2.2
    · exact .inl (edge h li q).2.1
    · exact .inl (edge h p tj).1
    · exact .inr ⟨rfl,rfl⟩
  intro v a
  by_cases n : v = y
  · exact .inr n
  left
  rw [h.2]
  exact fun u p => ⟨(edge h p tj).1,(a _ (.inr rfl)).resolve_right (fun q => n q.2),
    (a _ (.inl p)).resolve_right (fun q => n q.2)⟩

-- A column common to a base set, plus a matching on that set.
theorem fan (A : SetOf R) (z : C)
    (base : ∀ i, G i z ↔ A i) (only : ∀ i j, G i j → A i)
    (one : ∀ i k j, j ≠ z → G i j → G k j → i = k)
    (h : closed G L T) (l : ∃ i, L i) (t : ∃ j, T j) :
    T z ∧ ((L = A ∧ T = fun j => j = z) ∨
      ∃ i j, G i j ∧ j ≠ z ∧ L = (fun k => k = i) ∧ T = G i) := by
  obtain ⟨i,li⟩ := l
  obtain ⟨d,td⟩ := t
  have subA : sub L A := fun k a => only _ _ (edge h a td)
  have tz : T z := h.2.symm ▸ (show rows (BiLoss.flip G) L z from
    fun k a => (base k).mpr (subA _ a))
  refine ⟨tz,?_⟩
  by_cases e : ∃ j, T j ∧ j ≠ z
  · obtain ⟨j,tj,n⟩ := e
    have uniq := fun k a => one k i j n (edge h a tj) (edge h li tj)
    right
    refine ⟨i,j,edge h li tj,n,antisym uniq ?_,antisym (fun _ a => edge h li a) ?_⟩
    · rintro _ rfl
      exact li
    intro v g
    rw [h.2]
    intro k a
    exact (uniq _ a).symm ▸ g
  have eq : ∀ j, T j → j = z := fun j a => Classical.byContradiction fun n => e ⟨j,a,n⟩
  left
  refine ⟨antisym subA ?_,antisym eq ?_⟩
  · intro k a
    rw [h.1]
    intro j u
    exact (eq _ u).symm ▸ (base k).mpr a
  rintro _ rfl
  exact tz

end SparseMiddle
