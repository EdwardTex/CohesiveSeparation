import DeltaFamily

namespace RidgeMatrix
open DeltaFamily

inductive Node (I J : Type)
  | hub
  | row (i : I)
  | col (j : J)
  | helper (i : I)

variable {I J : Type} (M : I → J → Prop) (u : I → Prop) (v : J → Prop)

-- Non-anchor pairs whose full-anchor records are present.
def edge : Node I J → Node I J → Prop
  | .hub, .row i | .row i, .hub => u i
  | .hub, .col j | .col j, .hub => v j
  | .hub, .helper _ | .helper _, .hub => True
  | .row i, .col j | .col j, .row i => M i j
  | .row i, .helper k | .helper k, .row i => i = k
  | _, _ => False

-- Missing-anchor records are preloaded exactly for these public triples.
def filler : Node I J → Node I J → Prop
  | .row i, .col j | .col j, .row i => M i j
  | .row i, .helper k | .helper k, .row i => i = k
  | _, _ => False

def link (A : Type) (b w : Node I J) :=
  edge M u v .hub w ∧ edge M u v b w ∧ (∀ _ : A, filler M b w)

theorem write (A : Type) (empty : ∀ j, ¬v j) (i : I) (w : Node I J) :
    link M u v A (.row i) w ↔ w = .helper i := by
  cases w <;> simp [link,edge,filler,empty]
  exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,fun _ => h.symm⟩⟩

theorem probe (A : Type) (j : J) (w : Node I J) :
    link M u v A (.col j) w ↔ ∃ i, w = .row i ∧ u i ∧ M i j := by
  cases w <;> simp [link,edge,filler]
  exact fun _ t _ => t

theorem unique (A : Type) (j : J)
    (one : ∀ i k, u i → M i j → u k → M k j → i = k)
    (a b : Node I J) (ha : link M u v A (.col j) a) (hb : link M u v A (.col j) b) :
    a = b := by
  obtain ⟨i,rfl,h,t⟩ := (probe M u v A j a).mp ha
  obtain ⟨k,rfl,g,z⟩ := (probe M u v A j b).mp hb
  rw [one i k h t g z]

-- A write already marked this row. Each subsequent probe containing it
-- contributes one more to its local count.
theorem extra (A : Type) (i : I) :
    (∃ j, v j ∧ link M u v A (.col j) (.row i)) ↔
      u i ∧ ∃ j, v j ∧ M i j := by
  simp only [probe,Node.row.injEq]
  exact ⟨fun ⟨j,a,_,rfl,b,c⟩ => ⟨b,j,a,c⟩,fun ⟨a,j,b,c⟩ => ⟨j,b,i,rfl,a,c⟩⟩

theorem noLoss {V : Type} {P : Family V} {E : SetOf V} (her : hereditary P)
    (spare : ∀ C, birth P E C → ∀ x, E x →
      ∃ S, old P E S ∧ sub (drop C x) S ∧ ¬sub S (drop C x)) :
    ∀ U, ¬loss P E U := by
  intro U l
  obtain ⟨h,C,x,b,a,rfl⟩ := (lossIff her).mp l
  obtain ⟨S,s,m,n⟩ := spare C b x a
  exact n (h.2 S s m)

end RidgeMatrix
