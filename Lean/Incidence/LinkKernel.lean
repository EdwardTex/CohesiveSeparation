import LinkRows

namespace LinkKernel
open LinkCopy LinkRows
variable {V : Type} {F G : Shadow V} {ρ : V → V} {k : Nat} {a b : V}

abbrev Word (k : Nat) := Fin k → Bool
abbrev Code (k : Nat) := Word k ⊕ (Word k × (Word k → Bool))

structure Cover (G : Shadow V) (k : Nat) where
  bits : V → Word k
  exact : ∀ a b, G.mem a → G.mem b →
    (closed G a b ↔ ∃ i, bits a i = true ∧ bits b i = true)

theorem same (c : Cover G k) (u : G.mem a) (v : G.mem b)
    (e : c.bits a = c.bits b) : closed G a = closed G b := by
  funext i
  apply propext
  by_cases h : G.mem i
  · rw [c.exact _ _ u h,c.exact _ _ v h,e]
  have no : ∀ j, G.mem j → ¬closed G j i := by
    rintro j m (rfl|p)
    · exact h m
    exact h (G.valid i j (G.sym _ _ p))
  exact iff_of_false (no a u) (no b v)

theorem movedUnique (c : Cover G k) (m : moved G ρ)
    (u : G.mem a) (v : G.mem b) (n : ρ a ≠ a)
    (e : c.bits a = c.bits b) : a=b := by
  obtain ⟨_,d⟩ := m _ u n
  exact single d (same c u v e)

open Classical in
noncomputable def extra (F : Shadow V) (c : Cover G k) (ρ : V → V) (a : V) (w : Word k) :=
  decide (∃ i, G.mem i ∧ ρ i ≠ i ∧ c.bits i = w ∧ closed F a i)

open Classical in
noncomputable def code (F : Shadow V) (c : Cover G k) (ρ : V → V) (a : V) : Code k :=
  if ρ a = a then .inr (c.bits a,extra F c ρ a) else .inl (c.bits a)

theorem recover (p : Pull F G ρ) (m : moved G ρ) (c : Cover G k)
    (keep : ∀ i, F.mem i → G.mem i)
    (u : G.mem a) (v : G.mem b) (e : code F c ρ a = code F c ρ b) :
    closed F a = closed F b := by
  classical
  by_cases l : ρ a = a <;> by_cases r : ρ b = b <;> simp [code,l,r] at e
  · funext i
    apply propext
    by_cases z : ρ i = i
    · have h := congrFun (same c u v e.1) i
      simp only [closed,p.edge,l,r,z] at h
      exact Iff.of_eq h
    by_cases i0 : G.mem i
    · have test : ∀ j, extra F c ρ j (c.bits i) = true ↔ closed F j i := by
        intro j
        simp only [extra,decide_eq_true_eq]
        constructor
        · rintro ⟨t,o,_,h,d⟩
          have g := movedUnique c m i0 o z h.symm
          exact g.symm ▸ d
        exact fun d => ⟨i,i0,z,rfl,d⟩
      rw [← test a,← test b,e.2]
    have no : ¬ F.mem i := fun h => i0 (keep i h)
    have off : ∀ j, ρ j = j → ¬closed F j i := by
      rintro j w (rfl|q)
      · exact z w
      exact no (F.valid i j (F.sym _ _ q))
    exact iff_of_false (off a l) (off b r)
  · rw [movedUnique c m u v l e]

end LinkKernel
