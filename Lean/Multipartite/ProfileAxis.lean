import Maximal
import BiFreeze
import Cone

/- A coordinate can expose raw support when its witnesses depend only
   on objects exempt from that coordinate. -/
namespace ProfileAxis
open BiFreeze
variable {X C W : Type}
open scoped Classical

structure System (X C W : Type) where
  active : X → Prop
  asks : X → C → Prop
  pool : List W
  valid : X → C → W → Prop
  needs : X → C → W → X → Prop

def member (A : System X C W) (t : C → Nat) (x : X) :=
  ∃ S : X → Prop, S x ∧ (∀ y, S y → A.active y) ∧
    ∀ y, S y → ∀ c, A.asks y c →
      t c ≤ card A.pool (fun w => A.valid y c w ∧ ∀ z, A.needs y c w z → S z)

noncomputable def axis (c : C) (k : Nat) : C → Nat :=
  fun d => if d = c then k else 0

def Exempt (A : System X C W) (x : X) (c : C) :=
  ∀ w, A.valid x c w → ∀ z, A.needs x c w z → A.active z ∧ ¬A.asks z c

variable {A B : System X C W} {x : X} {c : C}

theorem slice (p : A.active x) (q : A.asks x c) (e : Exempt A x c) (k : Nat) :
    member A (axis c k) x ↔ k ≤ card A.pool (A.valid x c) := by
  constructor
  · rintro ⟨S,h,_,ok⟩
    have a := ok x h c q
    simp [axis] at a
    exact Nat.le_trans a (mono fun _ _ m => m.1)
  · intro le
    refine ⟨fun y => y = x ∨ (A.active y ∧ ¬A.asks y c),.inl rfl,?_,?_⟩
    · rintro y (rfl|h)
      · exact p
      · exact h.1
    · intro y m d hd
      by_cases eq : d = c
      · subst d
        have h := m.resolve_right (fun a => a.2 hd)
        subst y
        simp only [axis,if_pos]
        exact Nat.le_trans le (mono fun w _ a => ⟨a,fun z b => .inr (e w a z b)⟩)
      · simp [axis,eq]

theorem rigid (p : A.active x) (q : A.asks x c) (e : Exempt A x c)
    (p' : B.active x) (q' : B.asks x c) (e' : Exempt B x c)
    (pool : A.pool = B.pool)
    (inc : ∀ w ∈ A.pool, A.valid x c w → B.valid x c w)
    (same : ∀ t, member A t x ↔ member B t x) :
    ∀ w ∈ A.pool, B.valid x c w → A.valid x c w := by
  apply rigidity inc
  rw [pool]
  apply sameNat
  intro k _
  rw [← pool, ← slice p q e, same, slice p' q' e',pool]

end ProfileAxis

namespace SignedPair
open SilentCore Cone
variable {V : Type}

def member (G : Dig V) (k b : Nat) (x : V × Bool) :=
  ∃ S : V × Bool → Prop, S x ∧ ∀ y, S y →
    Many k (fun z => S (z,y.2) ∧ G y.1 z) ∧
    b ≤ 1 ∧ (b = 1 → S (y.1,!y.2))

theorem profile (G : Dig V) (k b : Nat) (x : V × Bool) :
    member G k b x ↔ coreAt G k x.1 ∧ b ≤ 1 := by
  constructor
  · rintro ⟨S,m,h⟩
    exact ⟨⟨fun y => S (y,x.2),m,fun y p => ⟨p,(h (y,x.2) p).1⟩⟩,(h x m).2.1⟩
  · rintro ⟨⟨S,m,h⟩,le⟩
    exact ⟨fun y => S y.1,m,fun y p => ⟨(h _ p).2,le,fun _ => p⟩⟩
end SignedPair

namespace Batch
open scoped Classical
open Layers
variable {V : Type} {P : Rel V → Rel V} {G H D : Rel V}

theorem incl (h : Sub G H) (x y : V) : InSome P G x y → InSome P H x y := by
  rintro ⟨S,p,t,a⟩
  exact ⟨S,fun i j m => h _ _ (p i j m),t,a⟩

-- D is any intermediate graph. Old objects are frozen at the endpoints.
-- A new object must already have permanent witnesses at insertion.
theorem frozen (mon : Mono P) (l : Sub G D) (r : Sub D H)
    (old : ∀ x y, G x y = true → InSome P H x y → InSome P G x y)
    (fresh : ∀ x y, G x y = false → D x y = true → InSome P H x y →
      ∃ R, Sub R G ∧ Sub R (P R) ∧ P (fun a b =>
        R a b || (D a b && decide (a = x ∧ b = y))) x y = true)
    (x y : V) (d : D x y = true) :
    InSome P D x y ↔ InSome P H x y := by
  refine ⟨incl r x y,fun m => ?_⟩
  cases e : G x y with
  | true => exact incl l x y (old x y e m)
  | false =>
    obtain ⟨R,s,t,w⟩ := fresh x y e d m
    let U := fun a b => R a b || (D a b && decide (a = x ∧ b = y))
    have ru : Sub R U := fun _ _ p => Bool.or_eq_true_iff.mpr (.inl p)
    refine ⟨U,?_,?_,by simp [U,d]⟩
    · intro a b p
      rcases Bool.or_eq_true_iff.mp p with h|h
      · exact l _ _ (s _ _ h)
      · exact (Bool.and_eq_true_iff.mp h).1
    · intro a b p
      rcases Bool.or_eq_true_iff.mp p with h|h
      · exact mon _ _ ru a b (t a b h)
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      exact w
end Batch
