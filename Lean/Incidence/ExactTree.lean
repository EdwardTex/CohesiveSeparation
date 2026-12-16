import Std

namespace ExactTree
variable {X I : Type}

-- The leaf case also permits an empty input domain.
def solves (S : I → X → Prop) (P : X → Prop) (U : X → Prop) : Nat → Prop
  | 0 => ∃ v : Prop, ∀ x, U x → (P x ↔ v)
  | n+1 => (∃ v : Prop, ∀ x, U x → (P x ↔ v)) ∨
      ∃ i, ∀ v : Prop, solves S P (fun x => U x ∧ (S i x ↔ v)) n

def test (S : I → X → Prop) (P : X → Prop) : Sum I Bool → X × Prop → Prop
  | .inl i, (x,_) => S i x
  | .inr false, (x,b) => P x ∨ b
  | .inr true, (x,b) => P x ∧ b

def hard (P : X → Prop) (x : X) : X × Prop := (x, ¬P x)

variable {S : I → X → Prop} {P U : X → Prop} {n : Nat}
  {W : X × Prop → Prop}

theorem leaf {J Y : Type} {Q V : Y → Prop} {T : J → Y → Prop}
    (h : ∃ v : Prop, ∀ x, V x → (Q x ↔ v)) : solves T Q V n := by
  cases n
  · exact h
  · exact Or.inl h

theorem more (h : solves S P U n) : solves S P U (n+1) := by
  induction n generalizing U with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with l | ⟨i,e⟩
    · exact Or.inl l
    · exact Or.inr ⟨i,fun v => ih (e v)⟩

theorem impossible {v : Prop} {x : X} (e : ∀ z, W z → (z.2 ↔ v))
    (h : ∀ b, W (x,b)) : False :=
  (e _ (h False)).mpr ((e _ (h True)).mp trivial)


theorem lift (h : solves S P U n) (w : ∀ z, W z → U z.1) :
    solves (test S P) Prod.snd W (n+1) := by
  induction n generalizing W U with
  | zero =>
    obtain ⟨v,h⟩ := h
    right
    by_cases e : v
    · refine ⟨.inr true, fun t => ⟨t, fun z a => ?_⟩⟩
      exact (and_iff_right ((h _ (w z a.1)).mpr e)).symm.trans a.2
    · refine ⟨.inr false, fun t => ⟨t, fun z a => ?_⟩⟩
      have u : ¬P z.1 := fun p => e ((h _ (w z a.1)).mp p)
      exact (or_iff_right u).symm.trans a.2
  | succ n ih =>
    rcases h with l | ⟨i,h⟩
    · exact more (ih (leaf l) w)
    · right
      exact ⟨.inl i, fun v => ih (h v) (fun z a => ⟨w z a.1,a.2⟩)⟩

theorem project (h : solves (test S P) Prod.snd W n)
    (w : ∀ x, U x → W (hard P x)) : solves S P U n := by
  induction n generalizing W U with
  | zero =>
    obtain ⟨v,e⟩ := h
    exact ⟨¬v, fun x a => (show P x ↔ ¬¬P x from ⟨fun hx hn => hn hx, Classical.byContradiction⟩).trans (not_congr (e _ (w x a)))⟩
  | succ n ih =>
    rcases h with ⟨v,e⟩ | ⟨i,h⟩
    · exact leaf ⟨¬v, fun x a => (show P x ↔ ¬¬P x from ⟨fun hx hn => hn hx, Classical.byContradiction⟩).trans (not_congr (e _ (w x a)))⟩
    cases i with
    | inl i => exact Or.inr ⟨i,fun v => ih (h v) (fun x a => ⟨w x a.1,a.2⟩)⟩
    | inr i =>
      apply more
      exact ih (h (i = false)) (fun x a => ⟨w x a,by cases i <;> simp [test,hard,Classical.em]⟩)

theorem contract (h : solves (test S P) Prod.snd W (n+1))
    (w : ∀ z, U z.1 → W z) : solves S P U n := by
  induction n generalizing W U with
  | zero =>
    rcases h with ⟨v,e⟩ | ⟨i,h⟩
    · exact ⟨False, fun x a => (impossible (W := W) e (fun b => w (x,b) a)).elim⟩
    cases i with
    | inl i =>
      refine ⟨False, fun x a => ?_⟩
      obtain ⟨v,e⟩ := h (S i x)
      exact (impossible e (fun b => ⟨w (x,b) a,Iff.rfl⟩)).elim
    | inr i =>
      exact project (h (i = false)) (fun x a =>
        ⟨w (hard P x) a,by cases i <;> simp [test,hard,Classical.em]⟩)
  | succ n ih =>
    rcases h with ⟨v,e⟩ | ⟨i,h⟩
    · exact leaf ⟨False, fun x a => (impossible e (fun b => w (x,b) a)).elim⟩
    cases i with
    | inl i =>
      exact Or.inr ⟨i,fun v => ih (h v) (fun z a => ⟨w z a.1,a.2⟩)⟩
    | inr i =>
      exact project (h (i = false)) (fun x a =>
        ⟨w (hard P x) a,by cases i <;> simp [test,hard,Classical.em]⟩)

theorem depth :
    solves (test S P) Prod.snd (fun _ => True) (n+1) ↔ solves S P (fun _ => True) n :=
  ⟨fun h => contract h (fun _ _ => trivial),fun h => lift h (fun _ _ => trivial)⟩

end ExactTree
