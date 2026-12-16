import Std

namespace BatchRails
-- l and h identify the first prefix coordinate and the extra query.
-- c denotes a double rail and f denotes completeness. The two label
-- signals p,n need only be complementary on well-formed words.
def column (l h c f b p n a : Prop) :=
  (¬h ∨ b) ∧ ((l ∧ b) ∨ c ∨ (f ∧ ((n ∧ a) ∨ (b ∧ ((p ∧ a) ∨ n)))))

variable {l h c f b p n a : Prop}

theorem monotone {C F B P N A : Prop} (ec : c → C) (ef : f → F)
    (eb : b → B) (ep : p → P) (en : n → N) (ea : a → A) :
    column l h c f b p n a → column l h C F B P N A := by
  unfold column
  grind

theorem valid (neg : n ↔ ¬p) (low : l → p → a) (high : h → ¬a) :
    column l h False True p p n a ↔ a := by
  unfold column
  grind

theorem mismatch (neg : n ↔ ¬p) (wrong : b ↔ ¬p) :
    column l h False True b p n a ↔ b := by
  unfold column
  grind

theorem partialWord (d : l → ¬h) : column l h False False b p n a ↔ l ∧ b := by
  unfold column
  grind

theorem double : column l h True f b p n a ↔ ¬h ∨ b := by
  simp [column]

-- Six simultaneous prefix queries. Every twin changes at most one.
def prefixBits (s : Fin 6 → Prop) := ∃ i : Fin 6, ∀ j, j ≠ i → (s j ↔ j.val < 3)

theorem distinct (s : Fin 6 → Prop) (m : prefixBits s) :
    (∃ i, s i ∧ i.val ≠ 0) ∧ ∃ j, ¬s j := by
  obtain ⟨i,h⟩ := m
  constructor
  · by_cases e : (1 : Fin 6) = i
    · exact ⟨2,(h 2 (by subst i; decide)).mpr (by decide),by decide⟩
    · exact ⟨1,(h 1 e).mpr (by decide),by decide⟩
  · by_cases e : (3 : Fin 6) = i
    · exact ⟨4,fun k => (by decide : ¬(4 : Fin 6).val < 3)
        ((h 4 (by subst i; decide)).mp k)⟩
    · exact ⟨3,fun k => (by decide : ¬(3 : Fin 6).val < 3) ((h 3 e).mp k)⟩

end BatchRails
