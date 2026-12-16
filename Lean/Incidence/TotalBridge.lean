import CloneCone

namespace TotalBridge

theorem pointBudget {T M p l r : Nat} (big : M < T) (two : 2 ≤ T)
    (pads : p ≤ T-2) (left : l ≤ 1) (right : r ≤ 1)
    (ok : T ≤ p+l+r) : l = 1 ∧ r = 1 ∧ M ≤ p+1 := by omega

-- In the point construction the base sees only the centres. In the
-- event construction the corresponding clause follows from RecipeCap.requireAll.
theorem pointBase {n : Nat} {left right : Fin n → Prop}
    (ok : Cone.Many n (fun i => left i ∧ right i)) :
    ∀ i, left i ∧ right i := CloneCone.allUsed ok

-- g, d, y, w, t stand for nonempty spokes. In the event construction
-- the last two variables name the same record.
structure Block (C : Type) (on : C → Prop) (out : Prop) where
  base : Prop
  g : C → Prop
  d : C → Prop
  y : C → Prop
  w : C → Prop
  t : C → Prop
  gate : ∀ i, g i → on i ∧ d i
  next : ∀ i, d i → g i ∧ y i
  left : ∀ i, y i → d i ∧ base
  both : base → ∀ i, y i ∧ w i
  right : ∀ i, w i → base ∧ t i
  last : ∀ i, t i → w i ∧ out

variable {C : Type} {on : C → Prop} {out : Prop}

def active (b : Block C on out) :=
  b.base ∨ ∃ i, b.g i ∨ b.d i ∨ b.y i ∨ b.w i ∨ b.t i

theorem reaches (b : Block C on out) (h : active b) : b.base := by
  rcases h with u | ⟨i,u|u|u|u|u⟩
  · exact u
  · exact (b.left i (b.next i (b.gate i u).2).2).2
  · exact (b.left i (b.next i u).2).2
  · exact (b.left i u).2
  · exact (b.right i u).1
  · exact (b.right i (b.last i u).1).1

theorem forces (i : C) (b : Block C on out) (h : active b) : (∀ j, on j) ∧ out := by
  have both := b.both (reaches b h)
  exact ⟨fun j => (b.gate j (b.next j (b.left j (both j).1).1).1).1,
    (b.last i (b.right i (both i).2).2).2⟩

theorem possible (i : C) :
    (∃ b : Block C on out, active b) ↔ (∀ j, on j) ∧ out := by
  constructor
  · rintro ⟨b,h⟩
    exact forces i b h
  rintro ⟨all,ok⟩
  let yes := fun _ : C => True
  let step := fun (_ : C) (_ : True) => And.intro True.intro True.intro
  exact ⟨⟨True,yes,yes,yes,yes,yes,fun j _ => ⟨all j,trivial⟩,step,step,
    fun _ _ => ⟨trivial,trivial⟩,step,fun _ _ => ⟨trivial,ok⟩⟩,Or.inl trivial⟩

end TotalBridge
