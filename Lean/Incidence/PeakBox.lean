import BiLevel

/- The birth budget controls the *shape* of the rectangle of
   intermediate cells. The classification includes empty shores. -/
namespace PeakBox
open BiBoundary BiLoss Cone ButterflyBlock DeltaFamily
variable {R C : Type} {G H : Mat R C} {x : R} {y : C}

def ends (H : Mat R C) (x : R) (y : C) :=
  ∀ L T, born H x y L T → L = BiLoss.flip H y ∨ L = rows H (H x)

theorem classify {P : R → Prop} {Q : C → Prop}
    (h : ∀ i j, G i y → G x j → (G i j ↔ P i ∧ Q j))
    {L T} (b : born (add G x y) x y L T) :
    L = BiLoss.flip (add G x y) y ∨ L = rows (add G x y) (add G x y x) ∨
    L = fun i => i = x ∨ G i y ∧ P i := by
  classical
  have a : ∀ i, L i → i = x ∨ G i y := fun _ u =>
    (edge b.1 u b.2.2).elim Or.inr (fun e => .inl e.1)
  by_cases t : ∃ j, T j ∧ j ≠ y
  · obtain ⟨j,v,n⟩ := t
    have c : ∀ k, T k → k ≠ y → G x k :=
      fun k r e => (edge b.1 b.2.1 r).resolve_right (fun w => e w.2)
    by_cases l : ∃ i, L i ∧ i ≠ x
    · obtain ⟨i,u,m⟩ := l
      have g := (a i u).resolve_left m
      right; right
      apply antisym
      · intro r d
        rcases a r d with e|e
        · exact .inl e
        exact .inr ⟨e,((h r j e (c j v n)).mp
          ((edge b.1 d v).resolve_right (fun w => n w.2))).1⟩
      · rintro r (rfl|⟨p,q⟩)
        · exact b.2.1
        rw [b.1.1]
        intro k w
        by_cases f : k = y
        · exact .inl (f.symm ▸ p)
        have s := c k w f
        exact .inl ((h r k p s).mpr ⟨q,((h i k g s).mp
          ((edge b.1 u w).resolve_right (fun z => f z.2))).2⟩)
    · right; left
      apply antisym
      · intro r d
        have e : r = x := Classical.byContradiction fun z => l ⟨r,d,z⟩
        subst r
        exact reflSub _
      · intro r d
        rw [b.1.1]
        exact fun k w => d k (edge b.1 b.2.1 w)
  · left
    apply antisym (fun _ u => edge b.1 u b.2.2)
    intro r d
    rw [b.1.1]
    intro k w
    have e : k = y := Classical.byContradiction fun z => t ⟨k,w,z⟩
    subst k
    exact d

theorem budget {P : R → Prop} {Q : C → Prop}
    (h : ∀ i j, G i y → G x j → (G i j ↔ P i ∧ Q j)) :
    few (add G x y) x y := by
  rintro A B D E ⟨_,a⟩ ⟨_,b⟩ ⟨_,d⟩ ⟨_,e⟩
  have := classify h a
  have hb := classify h b
  have hd := classify h d
  have he := classify h e
  grind

theorem twoEnds {P : R → Prop} (h : ∀ i j, G i y → G x j → (G i j ↔ P i)) :
    ends (add G x y) x y := by
  intro L T b
  rcases classify (P:=P) (Q:=fun _ => True) (fun i j u v => (h i j u v).trans
    (iff_of_eq (and_true _)).symm) b with a|a|a
  · exact .inl a
  · exact .inr a
  right
  apply antisym
  · intro r d k w
    rw [a] at d
    rcases d with rfl|⟨p,q⟩
    · exact w
    rcases w with w|⟨_,rfl⟩
    · exact .inl ((h r k p w).mpr q)
    exact .inl p
  · intro r d
    rw [b.1.1]
    exact fun k w => d k (edge b.1 b.2.1 w)

theorem line (m : ¬G x y) (b : ends (add G x y) x y)
    {i j} (p : cross G x y (i,j)) :
    (∀ a, G a y → G a j) ∨ (∀ c, G x c → G i c) := by
  have w := pairRow (H:=add G x y) (x:=x) (y:=y) (i:=i) (.inr ⟨rfl,rfl⟩) (.inl p.1)
  rcases b _ _ w with h|h
  · left
    intro a t
    have u : BiLoss.flip (add G x y) y a := .inl t
    rw [← h] at u
    exact (u j ⟨.inl p.2.1,.inl p.2.2⟩).resolve_right
      (fun z => m (z.1 ▸ t))
  · right
    intro c t
    have u : rows (add G x y) (fun k => add G x y x k ∧ add G x y i k) i :=
      fun _ e => e.2
    rw [h] at u
    exact (u c (.inl t)).resolve_right (fun z => m (z.2 ▸ t))


/- Intersecting a set of rows which are full, empty, or identical
   on the old neighborhood gives at most three right shores. -/
theorem profiles (Q : C → Prop)
    (shape : ∀ i, G i y → (∀ j, G x j → G i j) ∨
      (∀ j, G x j → ¬G i j) ∨ (∀ j, G x j → (G i j ↔ Q j))) :
    few (add G x y) x y := by
  let H := add G x y
  let V := fun j => j = y ∨ (G x j ∧ Q j)
  have casesL : ∀ L T, born H x y L T →
      L = rows H (H x) ∨ L = BiLoss.flip H y ∨ L = rows H V := by
    intro L T b
    have form : ∀ i, L i → (∀ j, G x j → G i j) ∨
        (∀ j, G x j → ¬G i j) ∨ (∀ j, G x j → (G i j ↔ Q j)) := by
      intro i u
      rcases edge b.1 u b.2.2 with h|⟨rfl,_⟩
      · exact shape _ h
      exact .inl (fun _ t => t)
    by_cases t : ∃ j, T j ∧ j ≠ y
    · obtain ⟨j,v,n⟩ := t
      have c : ∀ k, T k → k ≠ y → G x k :=
        fun k r e => (edge b.1 b.2.1 r).resolve_right (fun w => e w.2)
      have f : ∀ i, L i → (∀ k, G x k → G i k) ∨
          (∀ k, G x k → (G i k ↔ Q k)) := by
        intro i u
        rcases form i u with h|h|h
        · exact .inl h
        · exact False.elim (h j (c j v n) ((edge b.1 u v).resolve_right (fun w => n w.2)))
        exact .inr h
      by_cases a : ∃ i, L i ∧ (∀ k, G x k → (G i k ↔ Q k))
      · obtain ⟨i,u,w⟩ := a
        right; right
        apply antisym
        · rintro r p k (rfl|⟨d,q⟩)
          · exact edge b.1 p b.2.2
          exact .inl ((f r p).elim (fun h => h k d) (fun h => (h k d).mpr q))
        · intro r p
          rw [b.1.1]
          intro k d
          apply p
          by_cases e : k = y
          · exact .inl e
          exact .inr ⟨c _ d e,(w k (c _ d e)).mp
            ((edge b.1 u d).resolve_right (fun z => e z.2))⟩
      · left
        apply antisym
        · intro r p k z
          rcases z with g|⟨_,rfl⟩
          · exact .inl (((f r p).resolve_right (fun l => a ⟨r,p,l⟩)) k g)
          exact edge b.1 p b.2.2
        · intro r p
          rw [b.1.1]
          exact fun k d => p k (edge b.1 b.2.1 d)
    · right; left
      apply antisym (fun _ u => edge b.1 u b.2.2)
      intro r d
      rw [b.1.1]
      intro k w
      have e : k = y := Classical.byContradiction fun z => t ⟨k,w,z⟩
      subst k
      exact d
  rintro A B D E ⟨_,a⟩ ⟨_,b⟩ ⟨_,d⟩ ⟨_,e⟩
  have ha := casesL _ _ a
  have hb := casesL _ _ b
  have hd := casesL _ _ d
  have he := casesL _ _ e
  grind

end PeakBox
