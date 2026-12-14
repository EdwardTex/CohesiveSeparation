import TileFrontier

namespace TileGeometry
-- In the square representation, the two vertices on one side are
-- original edge identifiers. The other side consists of vertices and faces.
variable {V E F : Type}
structure Complex (endpt : V → E → Prop) (side : F → E → Prop) : Prop where
  simple : ∀ v w a b, v ≠ w → endpt v a → endpt w a → endpt v b → endpt w b → a = b
  meet : ∀ f g a b, f ≠ g → side f a → side g a → side f b → side g b → a = b
variable {endpt : V → E → Prop} {side : F → E → Prop}
def adj (endpt : V → E → Prop) (side : F → E → Prop) : Sum V F → E → Prop
  | .inl v => endpt v
  | .inr f => side f

theorem square (h : Complex endpt side) {x y : Sum V F} {a b : E}
    (d : x ≠ y) (k : a ≠ b) (i : adj endpt side x a) (j : adj endpt side y a)
    (p : adj endpt side x b) (q : adj endpt side y b) :
    ∃ v f, ((x = .inl v ∧ y = .inr f) ∨ (x = .inr f ∧ y = .inl v)) ∧
      endpt v a ∧ endpt v b ∧ side f a ∧ side f b := by
  cases x with
  | inl v =>
    cases y with
    | inl w => exact (k (h.simple v w a b (fun e => d (congrArg Sum.inl e)) i j p q)).elim
    | inr f => exact ⟨v,f,.inl ⟨rfl,rfl⟩,i,p,j,q⟩
  | inr f =>
    cases y with
    | inl v => exact ⟨v,f,.inr ⟨rfl,rfl⟩,j,q,i,p⟩
    | inr g => exact (k (h.meet f g a b (fun e => d (congrArg Sum.inr e)) i j p q)).elim

-- Edge signs are measured in cyclic order V -> E -> F -> V.
def cyclic (a b c : Bool) := (a == b) && (b == c)
def flow (a b c : Bool) := (a && !c) || (b && !a) || (c && !b)
def wire (s black : Bool) := if black then s else !s
theorem flag : ∀ s black : Bool,
    cyclic (wire s black) s s = black ∧ flow (wire s black) s s = !black := by decide
theorem reflected : ∀ s black : Bool, wire (!s) (!black) = wire s black ∧
    cyclic (wire s black) (!s) (!s) ≠ cyclic (wire s black) s s := by decide

-- Every mixed tile in the difficult region has the same exact set of
-- feasible demand pairs on its marker when the effective graph is acyclic.
open TilePeel SilentCore
theorem allLabels {H : Type} {J : H → E → Prop} {hue : H → Bool} {I : F → E → Prop} {main : F → Prop} {col : F → Bool}
    {A : Dig V} {own : H → V} {P : E → Prop}
    (s : Sparse I main col) (core : ∀ a, main a → ∃ j, hue j = col a ∧ ∀ f, J j f ↔ I a f)
    (t : Painted A J own hue) (B : Inventory I) (C : Inventory J)
    {k : V → Nat} {N : Nat} (h : Ordered (actual A J own P) k) (b : ∀ i, k i < N)
    {e : E} (p : P e) (seen : ∀ c, Seen I P col e c) (base need : Bool → Nat) :
    InMixed B P col base need e ↔
    (need true ≤ base true + 1 ∧ need false ≤ base false) ∨
    (need true ≤ base true ∧ need false ≤ base false + 1) := by
  have no : ¬ InMixed B P col base (plus base) e :=
    fun m => mixedSilent t C P base h b e (strip s core C m)
  rw [frontier s p no]
  constructor
  · rintro (a|⟨c,_,u,v⟩)
    · exact .inl ⟨Nat.le.step (a _),a _⟩
    · cases c
      · exact .inr ⟨v,u⟩
      · exact .inl ⟨u,v⟩
  · rintro (⟨u,v⟩|⟨u,v⟩)
    · exact .inr ⟨true,seen _,u,v⟩
    · exact .inr ⟨false,seen _,v,u⟩
end TileGeometry
