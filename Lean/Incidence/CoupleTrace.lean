import CoupleGraph

namespace CoupleTrace
open DeltaFamily ForkCover CoupleGraph

variable {V : Type} {req base cur : Family V} {E T : SetOf V}

def apart (A B : SetOf V) := ∀ v, B v → ¬A v

def top (req base cur : Family V) (E F : SetOf V) :=
  mask req base cur E F ∧ apart E F ∧ edge req base E F

def reduced (req base cur : Family V) (E F : SetOf V) :=
  base F ∨ F = E ∨ (mask req base cur E F ∧ ¬top req base cur E F)

theorem split (le : ∀ G, base G → cur G) (a : cur E)
    (uniform : ∀ F, req F → sub F T → F = T) :
    active req cur (union E T) ↔
      active req (reduced req base cur E) (union E T) ∨ top req base cur E T := by
  constructor
  · intro h
    by_cases t : top req base cur E T
    · exact .inr t
    left
    intro F r s
    by_cases b : base F
    · exact .inl b
    by_cases e : F = E
    · exact .inr (.inl e)
    refine .inr (.inr ⟨⟨⟨r,h F r s,b,e⟩,fun G k u =>
      h G k (fun x m => (u x m).elim Or.inl (s x))⟩,?_⟩)
    intro m
    have eq := uniform F r (fun v p => (s v p).resolve_left (m.2.1 v p))
    exact t (eq ▸ m)
  rintro (h|t)
  · intro F r s
    rcases h F r s with b|e|k
    · exact le _ b
    · exact e.symm ▸ a
    exact k.1.1.2.1
  exact t.1.2

theorem exclusive (h : top req base cur E T) :
    ¬active req (reduced req base cur E) (union E T) := by
  intro a
  rcases a T h.1.1.1 (fun _ m => .inr m) with b|e|k
  · exact h.1.1.2.2.1 b
  · exact h.1.1.2.2.2 e
  exact k.2 h

theorem count {A : Type} (L : List A) (old extra : A → Bool)
    (sep : ∀ a, old a = true → extra a = false) :
    (L.filter (fun x => old x || extra x)).length =
      (L.filter old).length + (L.filter extra).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases e : old x
    · cases f : extra x <;> simp [e,f,ih] <;> omega
    simp [e,sep x e,ih]
    omega

end CoupleTrace
