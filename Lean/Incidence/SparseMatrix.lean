import SparseMiddle

namespace SparseMatrix
open SparseMiddle

inductive Row (I J : Type)
  | data (i : I)
  | copy (i : I)
  | readAt (j : J)
  | spare (j : J)
  | anchor
  | padding
deriving DecidableEq

inductive Col (I J : Type)
  | writeAt (i : I)
  | spare (i : I)
  | data (j : J)
  | copy (j : J)
  | observer
  | padding
deriving DecidableEq

variable {I J : Type} (M : I → J → Prop) (u : I → Prop) (v : J → Prop)

def leftSet (j : J) : Row I J → Prop
  | .data i | .copy i => M i j
  | .anchor => True
  | _ => False

def rightBlock : Row I J → Prop
  | .readAt _ | .spare _ => True
  | _ => False

-- Matrix tests only use edges inside the two endpoint stars.
-- Outside vertices used for saturation are excluded by the guard columns.
def mat (z : Prop) : Row I J → Col I J → Prop
  | .data i, .writeAt k => i = k ∧ u i
  | .readAt j, .data l => j = l ∧ v j
  | i, .data j | i, .copy j => leftSet M j i
  | i, .writeAt _ | i, .spare _ => rightBlock i
  | i, .observer => z ∧ i ≠ .padding
  | _, .padding => False

theorem read (z : Prop) (j : J) (off : ¬v j) (r : Row I J) (c : Col I J) :
    part (mat M u v z) (.readAt j) (.data j) r c ↔
      (z ∧ leftSet M j r ∧ c = .observer) ∨
      ∃ i, M i j ∧ u i ∧ r = .data i ∧ c = .writeAt i := by
  cases r <;> cases c <;> simp [part,mat,rightBlock,leftSet] <;> grind

theorem write (z : Prop) (i : I) (empty : ∀ j, ¬v j) (off : ¬u i)
    (r : Row I J) (c : Col I J) :
    part (mat M u v z) (.data i) (.writeAt i) r c ↔
      z ∧ rightBlock r ∧ c = .observer := by
  cases r <;> cases c <;> simp [part,mat,rightBlock,leftSet] <;> grind

def intersects := ∃ i j, u i ∧ v j ∧ M i j

theorem thin (w : I → Prop) (sub : ∀ i, w i → u i)
    (single : ∀ i k, w i → w k → (∃ j, v j ∧ M i j) →
      (∃ j, v j ∧ M k j) → i = k) :
    (intersects M w v → intersects M u v) ∧
    ∀ j i k, v j → w i → w k → M i j → M k j → i = k := by
  constructor
  · rintro ⟨i,j,h,t,g⟩
    exact ⟨i,j,sub _ h,t,g⟩
  exact fun j i k a b c d e => single i k b c ⟨j,a,d⟩ ⟨j,a,e⟩

theorem aggregate (events hits value : Nat)
    (eq : value = 2*events + hits) : value > 2*events ↔ hits > 0 := by omega

end SparseMatrix
