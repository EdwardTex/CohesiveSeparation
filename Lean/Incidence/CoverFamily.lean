import Std

namespace CoverFamily

-- Clause names identify equal recipe sets. L lists receiver-minimal
-- clauses, G the globally minimal ones. S is closed under strict steps.
variable {A C : Type} {R : C → A → A → Prop} {L S : A → C → Prop} {G : C → Prop}

structure Rules (R : C → A → A → Prop) (L : A → C → Prop) (G : C → Prop) : Prop where
  sym : ∀ i x y, R i x y → R i y x
  used : ∀ a i, L a i → ∃ x y, R i x y
  miss : ∀ x y, ∃ i, G i ∧ ¬ R i x y
  proper : ∀ i, G i → ∃ x y, ¬ R i x y
  below : ∀ a i, L a i → ∃ j, G j ∧ ∀ x y, R j x y → R i x y
  anti : ∀ a i j, L a i → L a j → (∀ x y, R j x y → R i x y) → i = j
  minimal : ∀ a i j, G i → L a j → (∀ x y, R j x y → R i x y) → j = i

structure Blocked (R : C → A → A → Prop) (L S : A → C → Prop) (G : C → Prop)
    : Prop extends Rules R L G where
  seed : ∃ a i, S a i
  localState : ∀ {a i}, S a i → L a i
  step : ∀ {a i b c j}, S a i → R i b c → L c j → ¬ R j a b → S c j
  side : ∀ {a i b c z j}, S a i → R i b c → ¬ R i z c →
    L c j → ¬ R j a b → R j a z
  middle : ∀ {a i b c q}, S a i → R i b c → G q → ¬ R q a b →
    ∃ j, L c j ∧ ∀ x y, R j x y → R q x y

-- Global minimality turns containment at the middle into equality.
theorem enter (h : Blocked R L S G) {a i b c q}
    (s : S a i) (p : R i b c) (u : G q) (n : ¬ R q a b) : S c q := by
  obtain ⟨j,l,v⟩ := h.middle s p u n
  have e := h.minimal c q j u l v
  subst j
  exact h.step s p l n

theorem exchange (h : Blocked R L S G) {a i b c z q}
    (s : S a i) (p : R i b c) (u : G q) (n : ¬ R q a b) (m : ¬ R q a z) :
    R i z c := by
  exact Classical.byContradiction fun no =>
    m (h.side s p no (h.localState (enter h s p u n)) n)

def Active (S : A → C → Prop) (G : C → Prop) (a : A) := ∃ i, S a i ∧ G i

theorem absent (h : Blocked R L S G) {a} (s : Active S G a) (b : A) :
    ∃ q, S a q ∧ G q ∧ ¬ R q a b := by
  obtain ⟨i,l,u⟩ := s
  by_cases w : R i a b
  · obtain ⟨q,g,f⟩ := h.miss a b
    exact ⟨q,enter h l (h.sym _ _ _ w) g f,g,f⟩
  exact ⟨i,l,u,w⟩

-- Absence of all state receipts at (a,t) would let both coordinates
-- of an accepted recipe be replaced via t, yielding a contradiction.
theorem diagonal (h : Blocked R L S G) {a} (s : Active S G a) (t : A) :
    ∃ i, S a i ∧ R i a t := by
  apply Classical.byContradiction
  intro no
  have empty : ∀ i, S a i → ¬ R i a t := fun i v w => no ⟨i,v,w⟩
  obtain ⟨i,l,_⟩ := (show Active S G a from s)
  obtain ⟨b,c,p⟩ := h.used _ _ (h.localState l)
  have replace : ∀ x y, R i x y → R i t y := by
    intro x y r
    obtain ⟨q,v,g,n⟩ := absent h s x
    exact exchange h l r g n (empty _ v)
  have tt := replace c t (h.sym _ _ _ (replace b c p))
  obtain ⟨q,v,g,n⟩ := absent h s a
  exact empty i l (exchange h l tt g (empty _ v) n)

theorem every (h : Blocked R L S G) (t : A) : Active S G t := by
  obtain ⟨a,i,l⟩ := h.seed
  obtain ⟨b,c,p⟩ := h.used _ _ (h.localState l)
  obtain ⟨q,g,n⟩ := h.miss a b
  obtain ⟨j,s,r⟩ := diagonal h ⟨q,enter h l p g n,g⟩ t
  obtain ⟨m,u,f⟩ := h.miss c c
  exact ⟨m,enter h s r u f,u⟩

theorem shared (h : Blocked R L S G) {q} (g : G q) (t : A) : S t q := by
  obtain ⟨x,y,n⟩ := h.proper q g
  obtain ⟨k,w,d⟩ := diagonal h (every h x) y
  have atX := enter h w (h.sym _ _ _ d) g n
  by_cases r : R q y t
  · exact enter h atX r g n
  obtain ⟨k',w',d'⟩ := diagonal h (every h t) y
  exact enter h w' (h.sym _ _ _ d') g (fun z => r (h.sym _ _ _ z))

theorem common (h : Blocked R L S G) (a : A) (i : C) : L a i ↔ G i := by
  constructor
  · intro l
    obtain ⟨j,g,z⟩ := h.below a i l
    have e := h.anti a i j l (h.localState (shared h g a)) z
    exact e.symm ▸ g
  exact fun g => h.localState (shared h g a)

theorem complement (h : Blocked R L S G) {i b c z}
    (l : G i) (p : R i b c) (n : ¬ R i z c) (q : C) (g : G q) (a : A) :
    R q a b ∨ R q a z := by
  by_cases t : R q a b
  · exact .inl t
  exact .inr (h.side (shared h l a) p n ((common h c q).mpr g) t)

end CoverFamily
