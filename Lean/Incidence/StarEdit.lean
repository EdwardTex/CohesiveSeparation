import StarLayers

namespace StarEdit
open StarLayers Cone BlockTools
variable {X Y I : Type} {R : Rule X I} {E F : Y → X → Prop} {x : X} {y : Y}

def change (R : Rule X I) (E F : Y → X → Prop) :=
  (∃ v, leaf R F v ∧ ¬ leaf R E v) ∨ (∃ z, center R F z ∧ ¬ center R E z)

theorem endpoint (edit : ∀ z v, F z v → E z v ∨ (z = y ∧ v = x)) :
    change R E F ↔ leaf R F x ∧ center R F y ∧
      (¬ leaf R E x ∨ ¬ center R E y) := by
  classical
  constructor
  · intro rise
    apply Classical.byContradiction
    intro no
    have old (a : leaf R F x) (b : center R F y) : leaf R E x ∧ center R E y :=
      ⟨Classical.byContradiction (fun h => no ⟨a,b,Or.inl h⟩),
       Classical.byContradiction (fun h => no ⟨a,b,Or.inr h⟩)⟩
    let S := fun v => leaf R E v ∨ leaf R F v
    let T := fun z => center R E z ∨ center R F z
    have union : feasible R E S T := by
      constructor
      · intro v h
        by_cases a : leaf R E v
        · exact mono (fun _ q => ⟨q.1,Or.inl q.2⟩) ((greatest R E).1 v a)
        have b := h.resolve_left a
        apply mono _ ((greatest R F).1 v b)
        intro z q
        refine ⟨?_,Or.inr q.2⟩
        rcases edit z v q.1 with e|⟨rfl,rfl⟩
        · exact e
        · exact (a (old b q.2).1).elim
      · intro z h i
        by_cases a : center R E z
        · exact mono (fun _ q => ⟨q.1,q.2.1,Or.inl q.2.2⟩) ((greatest R E).2 z a i)
        have b := h.resolve_left a
        apply mono _ ((greatest R F).2 z b i)
        intro v q
        refine ⟨?_,q.2.1,Or.inr q.2.2⟩
        rcases edit z v q.1 with e|⟨rfl,rfl⟩
        · exact e
        · exact (a (old q.2.2 b).2).elim
    rcases rise with ⟨v,h,n⟩|⟨z,h,n⟩
    · exact n ⟨_,_,union,Or.inr h⟩
    · exact n ⟨_,_,union,Or.inr h⟩
  · rintro ⟨a,b,n|n⟩
    · exact Or.inl ⟨x,a,n⟩
    · exact Or.inr ⟨y,b,n⟩

-- The one heavy arm may have an arbitrary centre quota. A whole
-- group on that arm needs only the raw tests on the remaining arms.
theorem leafBlock {i : I} (label : R.label x = i)
    (light : ∀ j, j ≠ i → R.floor j = 1)
    (peers : Many (R.need i) (fun w => R.label w = i ∧ ∀ z, E z w ↔ E z x))
    (supply : Many (R.floor i) (fun z => E z x ∧ ready R E i z)) :
    leaf R E x ∧ ∀ z, E z x → ready R E i z → center R E z := by
  let T := fun z => E z x ∧ ready R E i z
  let S := fun w => (R.label w = i ∧ ∀ z, E z w ↔ E z x) ∨
    (R.label w ≠ i ∧ ∃ z, E z w ∧ T z)
  have ok : feasible R E S T := by
    constructor
    · rintro w (⟨l,h⟩|⟨d,z,e,t⟩)
      · rw [l]
        exact mono (fun a q => ⟨(h a).mpr q.1,q⟩) supply
      · rw [light _ d]
        exact ⟨fun _ => z,fun _ => ⟨e,t⟩,fun a b _ => Fin.ext (by omega)⟩
    · intro z t j
      by_cases h : j = i
      · subst j
        exact mono (fun _ p => ⟨(p.2 z).mpr t.1,p.1,Or.inl p⟩) peers
      · exact mono (fun _ p => ⟨p.1,p.2,Or.inr
          ⟨fun e => h (p.2.symm.trans e),z,p.1,t⟩⟩) (t.2 j h)
  exact ⟨⟨_,_,ok,Or.inl ⟨label,fun _ => Iff.rfl⟩⟩,fun _ e p => ⟨_,_,ok,e,p⟩⟩

end StarEdit
