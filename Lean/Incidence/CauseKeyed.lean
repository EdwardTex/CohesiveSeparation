import CauseTable
import Keyed

namespace CauseKeyed
open CauseTable Keyed
variable {A I K W E : Type}

def Builds (G : List E → Graph A I K W) :=
  ∀ ⦃X Y⦄, X ⊆ Y → ∀ S a, step (G X) S a → step (G Y) S a

theorem positive {G : List E → Graph A I K W} (h : Builds G) (q : A) :
    Pos (fun X => live (G X) q) := by
  rintro X Y s ⟨S,u,t⟩
  exact ⟨S,fun a m => h s S a (u a m),t⟩

theorem aggregate {G : List E → Graph A I K W} (h : Builds G) (old : A → Prop) :
    Pos (fun X => ∃ q, old q ∧ ¬live (G []) q ∧ live (G X) q) := by
  rintro X Y s ⟨q,o,n,l⟩
  exact ⟨q,o,n,positive h q s l⟩

-- Giving an existential certificate for a subset always defines a
-- positive function, even if validation itself uses negative tests.
def via (R : List E → W → Prop) (S : List E) :=
  ∃ X : List E, X ⊆ S ∧ ∃ w, R X w

theorem viaPos (R : List E → W → Prop) : Pos (via R) := by
  rintro X Y s ⟨Z,h,q⟩
  exact ⟨Z,List.Subset.trans h s,q⟩

theorem verifier {F : List E → Prop} (p : Pos F) {R : List E → W → Prop}
    (test : ∀ X, F X ↔ ∃ w, R X w) (S : List E) : via R S ↔ F S := by
  constructor
  · rintro ⟨X,m,q⟩
    exact p m ((test _).mpr q)
  · exact fun h => ⟨S,List.Subset.refl _,(test _).mp h⟩

-- The same edit identifiers are used at every subset. A reduction which
-- only preserves the all-on output cannot justify this equivalence.
theorem transfer {F H : List E → Prop} {B : List E}
    (eq : ∀ X, X ⊆ B → (F X ↔ H X)) (k : Nat) :
    Enough F B k ↔ Enough H B k := by
  constructor
  · intro e X m v
    obtain ⟨Y,d,n,t⟩ := e X m ((eq X m).mpr v)
    exact ⟨Y,d,n,(eq Y (List.Subset.trans d m)).mp t⟩
  · intro e X m v
    obtain ⟨Y,d,n,t⟩ := e X m ((eq X m).mp v)
    exact ⟨Y,d,n,(eq Y (List.Subset.trans d m)).mpr t⟩

end CauseKeyed
