import CauseTable

namespace StarFeedback
variable {V A I : Type}

-- Adding one requirement "the output is live" to each gate.
def gated (R : (V → Prop) → Prop) (q : V) (U : V → Prop) :=
  R U ∧ ∀ v, U v → U q

def live (R : (V → Prop) → Prop) (v : V) := ∃ U, R U ∧ U v

variable {R : (V → Prop) → Prop} {q v : V}
theorem read : live (gated R q) q ↔ live R q := by
  constructor
  · rintro ⟨U,h,t⟩
    exact ⟨U,h.1,t⟩
  · rintro ⟨U,h,t⟩
    exact ⟨U,⟨h,fun _ _ => t⟩,t⟩

theorem quiet (no : ¬live R q) : ¬live (gated R q) v := by
  rintro ⟨U,h,t⟩
  exact no ⟨U,h.1,h.2 _ t⟩

theorem exactGate (join : ∀ U W, R U → R W → R (fun v => U v ∨ W v)) :
    live (gated R q) v ↔ live R q ∧ live R v := by
  constructor
  · rintro ⟨U,h,t⟩
    exact ⟨⟨U,h.1,h.2 _ t⟩,U,h.1,t⟩
  · rintro ⟨⟨U,h,t⟩,W,g,p⟩
    exact ⟨_,⟨join U W h g,fun _ _ => Or.inl t⟩,Or.inr p⟩

-- Each old object is either fixed or in the band [2,3].
-- The upper level must project to a gate. The output has its own port.
structure Band (R : (V → Prop) → Prop) (q : V) (base now : A → Nat) (p : A) : Prop where
  low : base p = 2
  showPort : live (gated R q) q → now p = 3
  project : ∀ a, now a ≠ base a →
    base a = 2 ∧ now a = 3 ∧ ∃ v, live (gated R q) v

variable {base now : A → Nat} {p : A}

theorem changed (b : Band R q base now p) :
    (∃ a, now a ≠ base a) ↔ live R q := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨v,t⟩ := (b.project a h).2.2
    exact Classical.byContradiction (fun no => quiet no t)
  · intro h
    refine ⟨p,?_⟩
    rw [b.low,b.showPort (read.mpr h)]
    decide

theorem frozen (b : Band R q base now p) :
    (∀ a, now a = base a) ↔ ¬live R q := by
  constructor
  · intro e h
    obtain ⟨a,t⟩ := (changed b).mpr h
    exact t (e a)
  · intro no a
    exact Classical.byContradiction (fun t => no ((changed b).mp ⟨a,t⟩))

theorem localized (b : Band R q base now p) {k : Nat} (e : k ≠ 3) (a : A) :
    k ≤ now a ↔ k ≤ base a := by
  by_cases h : now a = base a
  · rw [h]
  obtain ⟨l,u,_⟩ := b.project a h
  omega

theorem interval (B : List I → (V → Prop) → Prop)
    (tables : List I → A → Nat)
    (b : ∀ S, Band (B S) q base (tables S) p)
    (positive : CauseTable.Pos (fun S => live (B S) q))
    {T : List I} (off : ¬live (B T) q) :
    ∀ S, S ⊆ T → ∀ a, tables S a = base a :=
  fun S sub => (frozen (b S)).mpr (fun h => off (positive sub h))

-- The same statements hold for the truss spokes, using their projection.
theorem independent {W E : Type} {F : (W → Prop) → Prop} {r : W}
    {before after : E → Nat} {e : E} (b : Band R q base now p)
    (d : Band F r before after e) :
    ((∀ a, now a = base a) ∧ (∀ a, after a = before a)) ↔ ¬live R q ∧ ¬live F r :=
  and_congr (frozen b) (frozen d)

end StarFeedback
