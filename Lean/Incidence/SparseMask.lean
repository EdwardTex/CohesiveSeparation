import DeltaFamily

namespace SparseMask
open DeltaFamily
variable {V : Type} {P Q : Family V} {E : SetOf V}

def extendsTo (Q : Family V) (E S : SetOf V) :=
  ∃ T, Q T ∧ sub E T ∧ sub S T

theorem trace (small : ∀ T, P T → Q T) (same : ∀ T, Q T → sub E T → P T)
    (S : SetOf V) : (maximal P S ∧ sub E S) ↔ (maximal Q S ∧ sub E S) := by
  constructor
  · rintro ⟨⟨h,m⟩,s⟩
    exact ⟨⟨small _ h,fun T t g => m T (same T t (comp s g)) g⟩,s⟩
  rintro ⟨⟨h,m⟩,s⟩
  exact ⟨⟨same S h s,fun T t g => m T (small _ t) g⟩,s⟩

-- Retain exactly the insertions that coexist with the new record.
def test (req D : Family V) (S : SetOf V) :=
  ∀ F, req F → sub F S → D F

theorem restricted (req D base : Family V) (subBase : ∀ F, base F → D F)
    (S : SetOf V) :
    let keep := fun F => base F ∨ (D F ∧ extendsTo (test req D) E F)
    (maximal (test req keep) S ∧ sub E S) ↔
      (maximal (test req D) S ∧ sub E S) := by
  apply trace
  · exact fun _ p F f s => (p F f s).elim (subBase F) And.left
  intro T q s F f u
  exact .inr ⟨q F f u,T,q,s,u⟩

-- An extension outside the stored table needs an edited record
-- using the new point and some point already in the candidate.
theorem repair {S : SetOf V} {v : V}
    (req D base : Family V)
    (two : ∀ F, req F → F v → ∃ u, F u ∧ u ≠ v)
    (old : test req base S) (new : test req D (put S v))
    (diff : ¬test req base (put S v)) :
    ∃ F, req F ∧ D F ∧ ¬base F ∧ F v ∧ ∃ u, S u ∧ F u := by
  apply Classical.byContradiction
  intro no
  apply diff
  intro F f subF
  by_cases h : F v
  · obtain ⟨u,t,n⟩ := two F f h
    exact Classical.byContradiction fun miss =>
      no ⟨F,f,new _ f subF,miss,h,u,(subF u t).resolve_right n,t⟩
  exact old F f (fun i u => (subF i u).resolve_right (fun e => h (e ▸ u)))

end SparseMask
