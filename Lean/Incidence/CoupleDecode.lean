import CoupleGraph
import ForkBound

namespace CoupleDecode
open DeltaFamily ForkCover CoupleGraph

variable {V : Type} {req base cur : Family V} {E F : SetOf V}

-- All old partners can be read back by scanning only preload holes
-- in the (bounded number of) identifiers returned for the new edit.
theorem holes (complete : RidgeRead.complete (active req cur))
    (a : past req base cur E F) :
    mask req base cur E F ↔ ∃ C, birth (active req cur) E C ∧ sub F C := by
  constructor
  · intro h
    obtain ⟨C,m,s⟩ := complete _ h.2
    exact ⟨C,birthIff.mpr ⟨m,fun x g => s x (.inl g)⟩,fun x g => s x (.inr g)⟩
  rintro ⟨C,t,s⟩
  obtain ⟨m,g⟩ := birthIff.mp t
  exact ⟨a,fun R r k => m.1 R r (fun x p => (k x p).elim (g x) (s x))⟩

def partialTable (req base cur : Family V) (E G : SetOf V) :=
  base G ∨ G = E ∨ mask req base cur E G

theorem equalLink (le : ∀ G, base G → cur G) (live : cur E)
    (S : SetOf V) (s : sub E S) :
    active req (partialTable req base cur E) S ↔ active req cur S := by
  constructor
  · intro h G r t
    rcases h G r t with b|b|b
    · exact le G b
    · exact b.symm ▸ live
    exact b.1.2.1
  intro h G r t
  by_cases b : base G
  · exact .inl b
  by_cases e : G = E
  · exact .inr (.inl e)
  exact .inr (.inr ⟨⟨r,h G r t,b,e⟩,fun J j u =>
    h J j (fun x p => (u x p).elim (s x) (t x))⟩)

-- An old active neighborhood is sparse in every prefix of an eligible
-- stream. Charge a compatible edit to its occurrence in a current facet.
theorem budget {A B : Type} (L : List A) (M : List B)
    (row : B → A → Bool) (cap : Nat)
    (hit : ∀ a ∈ L, ∃ b ∈ M, row b a = true)
    (lim : ∀ b ∈ M, (L.filter (row b)).length ≤ cap) :
    L.length ≤ M.length * cap :=
  ForkBound.charge row M L hit cap lim

end CoupleDecode
