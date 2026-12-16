import MutualSupport

namespace MutualMatrix
open MutualSupport
variable {V A I J : Type} {G : Host V A} {a b : A}
  {M : I → J → Prop} {R : I → Prop} {C : J → Prop}

def Connected (G : Host V A) :=
  ∀ S : A → Prop, (∃ i, S i) → (∀ i j, S i → G.need i j → S j) → ∀ i, S i

theorem spread (k : Connected G) {x} (h : Live G x) (i : A) :
    ∃ v, G.col v = i ∧ Live G v := by
  refine k (fun j => ∃ v, G.col v = j ∧ Live G v) ⟨_,x,rfl,h⟩ ?_ i
  rintro _ j ⟨v,rfl,p⟩ n
  obtain ⟨w,_,c,t⟩ := unfoldLive G p j n
  exact ⟨w,c,t⟩

-- A matrix edge has a row endpoint and a column endpoint.
-- The two side obligations can use the same third colour.
structure Layout (G : Host V A) (a b : A) (M : I → J → Prop)
    (R : I → Prop) (C : J → Prop) where
  row : I → V
  col : J → V
  need : G.need a b
  rows : ∀ v, G.col v = a → ∃ i, row i = v
  cols : ∀ v, G.col v = b → ∃ j, col j = v
  label : ∀ i, G.col (row i) = a
  incident : ∀ i j, G.adj (row i) (col j) → M i j
  left : ∀ i, Live G (row i) → R i
  right : ∀ j, Live G (col j) → C j
  extend : ∀ i j, M i j → R i → C j → Part G (row i) ∧ Part G (col j)

variable (L : Layout G a b M R C)

include L in
theorem hit (k : Connected G) (D : V → Prop)
    (low : ∀ v, Part G v → D v) (high : ∀ v, D v → Live G v) :
    (∃ v, D v) ↔ ∃ i j, M i j ∧ R i ∧ C j := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,c,p⟩ := spread k (high _ h) a
    obtain ⟨i,rfl⟩ := L.rows _ c
    have n := L.need
    rw [← L.label i] at n
    obtain ⟨v,e,t,q⟩ := unfoldLive G p b n
    obtain ⟨j,rfl⟩ := L.cols _ t
    exact ⟨i,j,L.incident i j e,L.left i p,L.right j q⟩
  · rintro ⟨i,j,m,r,s⟩
    exact ⟨_,low _ (L.extend i j m r s).1⟩

theorem lookup (j : J) (n : G.need b a) (p : G.col (L.col j) = b)
    (yes : C j) (D : V → Prop)
    (low : ∀ v, Part G v → D v) (high : ∀ v, D v → Live G v) :
    D (L.col j) ↔ ∃ i, M i j ∧ R i := by
  constructor
  · intro h
    rw [← p] at n
    obtain ⟨v,e,c,t⟩ := unfoldLive G (high _ h) a n
    obtain ⟨i,rfl⟩ := L.rows _ c
    exact ⟨i,L.incident _ _ (G.sym e),L.left i t⟩
  · rintro ⟨i,m,r⟩
    exact low _ (L.extend i j m r yes).2

end MutualMatrix
