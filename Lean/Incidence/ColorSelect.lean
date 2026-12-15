import ColorEdit

namespace ColorLayer
open DeltaFamily ColorCount Mass
open scoped Classical
variable {V I J : Type} {P : Family V} {E X Y W : SetOf V}
  {M : Model V I J} {L : List (SetOf V)} {j : J}

def touched (c : V → I) (E : SetOf V) (i : I) := ∃ x, E x ∧ c x = i

def editedBudget (M : Model V I J) (E : SetOf V) (b : Nat) :=
  ∀ j i, M.r i < M.s j i → touched M.c E i → size M.D M.c E i + b ≤ M.r i + 1

def red (M : Model V I J) (E W : SetOf V) : SetOf V :=
  fun z => W z ∧ touched M.c E (M.c z)

def blue (M : Model V I J) (E W : SetOf V) : SetOf V :=
  fun z => W z ∧ ¬touched M.c E (M.c z)

structure Local (M : Model V I J) (P : Family V) (E : SetOf V)
    (L : List (SetOf V)) : Prop where
  h : hereditary P
  d : FaceCount.Ground M.D
  rs : ∀ j i, M.r i ≤ M.s j i
  cover : ∀ F, birth P E F ↔ F ∈ L
  cost : editedBudget M E L.length

theorem selectRed (a : Local M P E L) (w : P W) (t : wit M j W) (e : sub E W)
    (n : obj M Y) (u : sub (blue M E Y) W) :
    ∃ X, sub E X ∧ sub X W ∧ obj M X ∧ sub (blue M E Y) X ∧
      ∀ F, birth P E F → sub (red M E X) F → sub (red M E W) F := by
  have er : sub E (red M E W) := fun z p => ⟨e z p,z,p,rfl⟩
  obtain ⟨m,i⟩ := NetDelta.complete a.h a.d.all w
  have b := (a.cover _).mp (birthIff.mpr ⟨m,comp e i⟩)
  obtain ⟨A,o,r,f,g⟩ := FaceBarrier.hit a.d er (L.erase (PrefixEnum.greedy P M.D W))
  let B := DeltaFamily.union A (blue M E Y)
  have bw : sub B W := fun z p => p.elim (fun s => (r z s).1) (u z)
  have bound : ∀ v, size M.D M.c B v ≤ M.r v := by
    intro v
    by_cases touch : touched M.c E v
    · by_cases q : M.r v < M.s j v
      · have c := a.cost j v q touch
        have l := List.length_erase_of_mem b
        have z := List.length_pos_of_mem b
        have k := FaceCount.splitSize M.D o
        have y : size M.D M.c (FaceCount.rest A E) v ≤ num M.D (FaceCount.rest A E) :=
          Mass.mono _ (fun _ _ s => s.1)
        have ba : sub (part M.c B v) (part M.c A v) := by
          rintro z ⟨p|p,h⟩
          · exact ⟨p,h⟩
          exact (p.2 (h.symm ▸ touch)).elim
        apply Nat.le_trans (show size M.D M.c B v ≤ size M.D M.c A v from
          Mass.mono _ (fun _ _ => ba _))
        rw [ColorCount.split M.D M.c o]
        omega
      exact Nat.le_trans (less (D:=M.D) (c:=M.c) bw v) (by rw [t v]; omega)
    rw [←n v]
    apply Mass.mono
    rintro z _ ⟨p|p,h⟩
    · exact (touch (h ▸ (r z p).2)).elim
    exact ⟨p.1,h⟩
  obtain ⟨X,k,v,s⟩ := ColorCount.complete a.d bw bound
    (fun j' => Nat.le_trans (a.rs j j') (Nat.le_of_eq (t j').symm))
  refine ⟨X,fun z p => k z (.inl (o z p)),v,s,fun z p => k z (.inr p),?_⟩
  intro F y x
  by_cases q : F = PrefixEnum.greedy P M.D W
  · subst F
    exact fun _ p => i _ p.1
  exact g F ((List.mem_erase_of_ne q).mpr ((a.cover _).mp y))
    (fun z p => x z ⟨k _ (.inl p),(r z p).2⟩)

end ColorLayer
