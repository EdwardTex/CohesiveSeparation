import PortMessages

namespace PortShape

variable {A I : Type} [DecidableEq I]

structure Rule (A I : Type) where
  src : I → A
  rev : I → I
  inv : ∀ i, rev (rev i) = i
  k : I → Nat

variable (R : Rule A I)

def slots (i j : I) := PortMessages.residual (R.k j) (R.rev i) j

def arc (i j : I) :=
  0 < R.k i ∧ R.src (R.rev i) = R.src j ∧ 0 < slots R i j

inductive Path (S : I → Prop) : I → I → Prop where
  | base (i) : S i → Path S i i
  | push {i j l} : Path S i j → S l → arc R j l → Path S i l

structure Cyclic (S : I → Prop) : Prop where
  internal : ∀ i, S i → ∃ j, S j ∧ arc R i j
  connected : ∀ i j, S i → S j → Path R S i j

def straight (S : I → Prop) :=
  ∀ i j, S i → S j → arc R i j → j = R.rev i

def linear (S : I → Prop) :=
  ∀ i j, S i → S j → arc R i j →
    slots R i j = 1 ∧ ∀ l, S l → arc R i l → l = j

variable {R} {S : I → Prop} {i j : I}

theorem reverseWeight (i : I) :
    slots R i (R.rev i) = R.k (R.rev i) - 1 := by
  simp [slots, PortMessages.residual]

theorem orbit (h : straight R S) (p : Path R S i j) :
    S j ∧ (j = i ∨ j = R.rev i) := by
  induction p with
  | base s => exact ⟨s,.inl rfl⟩
  | push _ q e ih =>
    refine ⟨q,?_⟩
    rw [h _ _ ih.1 q e]
    rcases ih.2 with a|a
    · exact Or.inr (congrArg R.rev a)
    · rw [a,R.inv]
      exact Or.inl rfl

theorem returns (c : Cyclic R S) (h : straight R S) (s : S i) :
    S (R.rev i) ∧ arc R i (R.rev i) := by
  obtain ⟨j,t,a⟩ := c.internal _ s
  rw [← h _ _ s t a]
  exact ⟨t,a⟩

theorem shape (c : Cyclic R S) (h : straight R S) (s : S i) :
    S j ↔ j = i ∨ j = R.rev i := by
  constructor
  · intro t
    exact (orbit h (c.connected _ _ s t)).2
  · rintro (rfl|rfl)
    · exact s
    · exact (returns c h s).1

theorem two (c : Cyclic R S) (h : straight R S) (l : linear R S) (s : S i) :
    R.k i = 2 := by
  obtain ⟨t,_⟩ := returns c h s
  obtain ⟨u,a⟩ := returns c h t
  have p := (l _ _ t u a).1
  rw [reverseWeight,R.inv] at p
  omega

theorem separate (c : Cyclic R S) (h : straight R S) (s : S i)
    (eq : R.src i = R.src (R.rev i)) : i = R.rev i := by
  apply Classical.byContradiction
  intro d
  have a := (returns c h s).2.1
  have e : arc R i i := ⟨a,eq.symm,by simpa [slots,PortMessages.residual,d] using a⟩
  exact d (h _ _ s s e)

-- Two positive forward slots may use the same port only at multiplicity two.
theorem branch (n : ¬ linear R S) : ∃ i j l, S i ∧ S j ∧ S l ∧
    arc R i j ∧ arc R i l ∧ (j = l → 2 ≤ slots R i j) := by
  classical
  apply Classical.byContradiction
  intro no
  apply n
  intro a b sa sb ab
  constructor
  · have p := ab.2.2
    apply Classical.byContradiction
    intro ne
    exact no ⟨a,b,b,sa,sb,sb,ab,ab,fun _ => by omega⟩
  · intro l sl al
    apply Classical.byContradiction
    intro d
    exact no ⟨a,b,l,sa,sb,sl,ab,al,fun e => (d e.symm).elim⟩

end PortShape
