import ContactPeel
import BlendScale

namespace BlendFreeze
open FacetGate FacetFreeze ContactPeel
variable {X I : Type}

-- When the private faces of each backup disappear the central simplex
-- alone bounds every surviving count. At the cut every face has a cover.
theorem plateau (L : Layer X I) (R : (I → Nat) → Prop)
    (mono : monotone R) (inc : Isotone L)
    (main : X → Prop) (T : I → Nat)
    (floorBound : ∀ x, L.obj x → below T (L.count L.obj x))
    (leaf : ∀ x, L.obj x → ¬main x → below (L.count L.obj x) T)
    (center : ∀ x, L.obj x → main x → below (L.count main x) T)
    (x : X) : kept L R x ↔ L.obj x ∧ R T := by
  constructor
  · rintro ⟨S,v,h⟩
    refine ⟨(v x h).1,Classical.byContradiction (fun bad => ?_)⟩
    have sub : ∀ y, S y → main y := by
      intro y a
      apply Classical.byContradiction
      intro n
      have b := inc S L.obj (fun z m => (v z m).1) y
      exact bad (mono _ _ (fun i => Nat.le_trans (b i)
        (leaf y (v y a).1 n i)) (v y a).2)
    exact bad (mono _ _ (fun i => Nat.le_trans (inc _ _ sub x i)
      (center x (v x h).1 (sub x h) i)) (v x h).2)
  · rintro ⟨o,h⟩
    exact ⟨L.obj,fun y m => ⟨m,mono _ _ (floorBound y m) h⟩,o⟩

-- A simplex witness that is not the central simplex would have to
-- include at least one underpaid record.
theorem force (live main : X → Prop) (score : X → Nat)
    (T : Nat) (ok : ∀ y, live y → T ≤ score y)
    (alt : ∀ x, live x → main x →
      (∀ y, main y → live y) ∨ ∃ z, live z ∧ score z < T)
    (x : X) (h : live x) (m : main x) : ∀ y, main y → live y := by
  rcases alt x h m with all|⟨z,u,v⟩
  · exact all
  · exact False.elim (Nat.not_lt.mpr (ok z u) v)

-- For a shield of records with no simplex, the conjunction ignores it.
theorem inert (L M : Layer X Bool) (T : Nat)
    (base : X → Prop)
    (zeros : ∀ S x, ¬base x → L.count S x false = 0)
    (orig : ∀ x, M.obj x → base x)
    (same : ∀ S, (∀ x, S x → base x) → ∀ x, S x →
      (L.obj x ↔ M.obj x) ∧ L.count S x = M.count S x)
    (x : X) :
    kept L (fun v => 1 ≤ v false ∧ T ≤ v true) x ↔
    kept M (fun v => 1 ≤ v false ∧ T ≤ v true) x := by
  apply ContactPeel.restrict L _ base M _ orig same
  intro S h y hy
  apply Classical.byContradiction
  intro n
  have a : 1 ≤ L.count S y false := (h y hy).2.1
  rw [zeros S y n] at a
  omega

end BlendFreeze
