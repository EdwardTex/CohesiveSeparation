import BatchSlots

namespace BatchGame
open BatchSlots
variable {S : Type}

-- A legal policy chooses from earlier replies. Once x and y are
-- disclosed, the only two possible data rows have hidden tags false/true.
def run (q : (S → Bool) → S → Bool) (x y z : S → Bool) (tag : Bool) :=
  ∀ i, z i = reply (y i) (x i) (q z i) tag

def label (p : Prop) (tag : Bool) := tag = false ∨ p

def recovers (q : (S → Bool) → S → Bool) (win : (S → Bool) → (S → Bool) → Prop) :=
  ∀ x y z b c, run q x y z b → run q x y z c →
    (label (win x y) b ↔ label (win x y) c)

theorem refRun (q : (S → Bool) → S → Bool) (x y z : S → Bool) :
    run q x y z false ↔ z = y := by
  simp [run, reply, funext_iff]

theorem aliasing (q : (S → Bool) → S → Bool) (x y z : S → Bool) :
    run q x y z false ∧ run q x y z true ↔ z = y ∧ x = q y := by
  rw [refRun]
  by_cases e : z = y
  · subst z
    rw [and_iff_right rfl,and_iff_right rfl,← sameData y x (q y)]
    simp [run,reply,eq_comm]
  · simp [e]

theorem game (q : (S → Bool) → S → Bool) (win : (S → Bool) → (S → Bool) → Prop) :
    recovers q win ↔ ∀ y, win (q y) y := by
  constructor
  · intro ok y
    obtain ⟨a,b⟩ := (aliasing q (q y) y y).mpr ⟨rfl,rfl⟩
    exact ((ok _ _ _ _ _ a b).mp (Or.inl rfl)).resolve_left (by decide)
  · intro h x y z b c u v
    cases b <;> cases c
    · exact Iff.rfl
    · obtain ⟨_,e⟩ := (aliasing _ _ _ _).mp ⟨u,v⟩
      simp [label,e,h]
    · obtain ⟨_,e⟩ := (aliasing _ _ _ _).mp ⟨v,u⟩
      simp [label,e,h]
    · exact Iff.rfl

end BatchGame
