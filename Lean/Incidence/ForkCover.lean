import RidgeRead

namespace ForkCover
open DeltaFamily
variable {V : Type} {A E S : SetOf V} {P : Family V}

def trace (S C : SetOf V) := fun v => S v ∧ C v

-- One point separates a chosen maximal trace from each non-covering trace.
theorem separate (L : List (SetOf V)) (A : SetOf V) :
    ∃ D : List V, D.length ≤ L.length ∧ (∀ x ∈ D, A x) ∧
      ∀ C ∈ L, (∀ x ∈ D, C x) → sub A C := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons C L ih =>
    obtain ⟨D,h,a,k⟩ := ih
    by_cases s : sub A C
    · refine ⟨D,by simp; omega,a,?_⟩
      intro U u g
      rcases List.mem_cons.mp u with rfl|m
      · exact s
      exact k U m g
    have out : ∃ x, A x ∧ ¬ C x :=
      Classical.byContradiction fun n => s fun x m =>
        Classical.byContradiction fun p => n ⟨x,m,p⟩
    obtain ⟨x,m,n⟩ := out
    refine ⟨x::D,by simpa using h,?_,?_⟩
    · intro y b
      exact (List.mem_cons.mp b).elim (fun e => e.symm ▸ m) (a y)
    intro U u g
    rcases List.mem_cons.mp u with rfl|t
    · exact (n (g _ (by simp))).elim
    exact k U t (fun y b => g y (List.mem_cons_of_mem _ b))

theorem cut (c : RidgeRead.complete P) (L : List (SetOf V))
    (full : ∀ C, birth P E C → ¬sub A C → C ∈ L)
    (top : ∀ C, birth P E C → sub A C → sub (trace S C) A) :
    ∃ D : List V, D.length ≤ L.length ∧ (∀ x ∈ D, A x) ∧
      ∀ v, S v → ¬ A v → ¬ P (put (union E (fun x => x ∈ D)) v) := by
  obtain ⟨D,h,a,k⟩ := separate L A
  refine ⟨D,h,a,?_⟩
  intro v m n feasible
  obtain ⟨C,r,t⟩ := c _ feasible
  have b : birth P E C := birthIff.mpr ⟨r,fun x g => t x (.inl (.inl g))⟩
  have cover : sub A C := Classical.byContradiction fun no =>
    no (k C (full C b no) (fun x g => t x (.inl (.inr g))))
  exact n (top C b cover v
    ⟨m,t v (.inr rfl)⟩)

def active (req cur : Family V) (U : SetOf V) :=
  ∀ F, req F → sub F U → cur F

-- A failed extension in the early snapshot gives a ridge inside
-- the fixed seed, completed by v in a later edit.
theorem future {req cur last : Family V} {B : SetOf V} {v : V}
    (a : active req cur B) (s : sub B S) (ok : active req last S)
    (m : S v) (bad : ¬active req cur (put B v)) :
    ∃ F, req F ∧ last F ∧ ¬cur F ∧ F v ∧ sub (drop F v) B := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro F f h
  have l : sub (drop F v) B := fun x t => (h x t.1).resolve_right t.2
  by_cases vF : F v
  · exact Classical.byContradiction fun n =>
      no ⟨F,f,ok F f (fun x t => (h x t).elim (s x) (fun e => e.symm ▸ m)),n,vF,l⟩
  exact a F f (fun x t => l x ⟨t,fun e => vF (e ▸ t)⟩)

end ForkCover
