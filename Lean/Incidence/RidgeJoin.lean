import RidgeRead

namespace RidgeJoin
open DeltaFamily
variable {V : Type} {E F : SetOf V} {v : V}

-- A codimension one face is called a ridge. No finite-set library is
-- needed once a rank family is supplied as an antichain.
def ridge (E R : SetOf V) := ∃ a, E a ∧ R = drop E a

theorem opposite (rank : Family V) (e : rank E) (f : rank F)
    (ne : F ≠ E) (small : sub F (put E v)) (out : ¬E v)
    (anti : ∀ X Y, rank X → rank Y → sub X Y → X = Y)
    (swap : ∀ a, E a → ¬E v → rank (put (drop E a) v)) :
    ∃ R, ridge E R ∧ put R v = F := by
  have ex : ∃ a, E a ∧ ¬F a :=
    Classical.byContradiction fun n =>
      ne (anti _ _ e f (fun x h => Classical.byContradiction fun q => n ⟨x,h,q⟩)).symm
  obtain ⟨a,h,n⟩ := ex
  refine ⟨drop E a,⟨a,h,rfl⟩,(anti _ _ f (swap a h out) ?_).symm⟩
  intro y g
  exact (small y g).imp (fun t => ⟨t,fun e => n (e ▸ g)⟩) id

-- The adjacent heavy target is pinned by one changed ridge and a
-- second heavy ridge. No general p-way intersection oracle is needed.
theorem pairKey {a b : V} (ab : a ≠ b) :
    union (drop E a) (drop E b) = E := by
  apply antisym (fun _ h => h.elim And.left And.left)
  intro y g
  by_cases h : y = a
  · exact .inr ⟨g,fun z => ab (h.symm.trans z)⟩
  exact .inl ⟨g,h⟩

variable {R : Type}
def join (arms : SetOf R) (adj : R → V → Prop) (v : V) :=
  ∀ r, arms r → adj r v

theorem patch (arms : SetOf R) (base cur : R → V → Prop)
    (grow : ∀ r v, base r v → cur r v) (x : V) :
    join arms cur x ↔ join arms base x ∨
      ((∃ r, arms r ∧ cur r x ∧ ¬base r x) ∧ join arms cur x) := by
  constructor
  · intro h
    by_cases b : join arms base x
    · exact .inl b
    exact .inr ⟨Classical.byContradiction fun n =>
      b (fun r f => Classical.byContradiction fun g => n ⟨r,f,h r f,g⟩),h⟩
  exact fun h => h.elim (fun b r a => grow r x (b r a)) And.right

-- Exact split of the only entries that need updating. A newly
-- materialized key can scan one promoted ridge for its whole list.
theorem refresh (arms : SetOf R) (before after : R → V → Prop)
    (grow : ∀ r v, before r v → after r v)
    (old new : R → Prop) (up : ∀ r, old r → new r)
    (x : V) :
    ((∀ r, arms r → new r) ∧ join arms after x) ↔
      ((∀ r, arms r → old r) ∧ (join arms before x ∨
        ((∃ r, arms r ∧ after r x ∧ ¬before r x) ∧ join arms after x))) ∨
      ((∀ r, arms r → new r) ∧ (∃ r, arms r ∧ ¬old r) ∧ join arms after x) := by
  rw [← patch arms before after grow]
  constructor
  · rintro ⟨h,g⟩
    by_cases all : ∀ r, arms r → old r
    · exact .inl ⟨all,g⟩
    exact .inr ⟨h,Classical.byContradiction fun n =>
      all (fun r f => Classical.byContradiction fun no => n ⟨r,f,no⟩),g⟩
  rintro (⟨h,g⟩|⟨h,_,g⟩)
  · exact ⟨fun r a => up r (h r a),g⟩
  exact ⟨h,g⟩

end RidgeJoin
