import Std
namespace TraceGate

variable {I : Type} {c : (I → Prop) → Prop} {Y : I → Prop}

def mono (c : (I → Prop) → Prop) :=
  ∀ U W, (∀ i, U i → W i) → c U → c W

def contacts (c : (I → Prop) → Prop) (Y : I → Prop) :=
  c (fun _ => True) ∧ ∀ J : I → Prop, (∃ i, J i) →
    (∃ i, J i ∧ Y i) ∨ c (fun i => ¬J i)

-- J is the incidence pattern of one contact row. Its extra column
-- belongs to the circuit in which exactly the complement of J is on.
theorem read (m : mono c) : contacts c Y ↔ c Y := by
  constructor
  · rintro ⟨top,all⟩
    by_cases full : ∀ i, Y i
    · exact m _ _ (fun i _ => full i) top
    have non : ∃ i, ¬Y i := Classical.byContradiction fun no =>
      full (fun i => Classical.byContradiction fun t => no ⟨i,t⟩)
    rcases all (fun i => ¬Y i) non with ⟨i,no,yes⟩ | r
    · exact (no yes).elim
    · exact m _ _ (fun _ h => Classical.byContradiction h) r
  · intro p
    refine ⟨m _ _ (fun _ _ => trivial) p,?_⟩
    intro J _
    by_cases h : ∃ i, J i ∧ Y i
    · exact Or.inl h
    · exact Or.inr (m _ _ (fun i y j => h ⟨i,j,y⟩) p)

theorem active (base pins keys extra : Nat) :
    base + pins + 1 ≤ base + keys + pins + extra ↔ 0 < keys ∨ 0 < extra := by omega

theorem silent {base pins keys : Nat} (cap : keys ≤ pins) :
    base + keys < base + pins + 1 := by omega

-- An r-face between two consecutive bags gets one fixed support at
-- threshold three. The two bag witnesses are therefore both necessary.
theorem link {a b : Nat} (l : a ≤ 1) (r : b ≤ 1) :
    3 ≤ 1 + a + b ↔ a = 1 ∧ b = 1 := by omega

theorem chain {P : Nat → Prop} {n : Nat}
    (left : ∀ i, i < n → P (i+1) → P i)
    (right : ∀ i, i < n → P i → P (i+1)) (k : Nat) (h : k ≤ n) :
    P k ↔ P 0 := by
  induction k with
  | zero => exact Iff.rfl
  | succ i ih => exact (Iff.intro (left i h) (right i h)).trans (ih (by omega))

end TraceGate
