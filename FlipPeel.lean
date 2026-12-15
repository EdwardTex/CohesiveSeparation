import TimeTiles
import NetDelta

namespace FlipPeel
open DeltaFamily
variable {E : Type} {e : E} {r k : Nat}
abbrev Score (E : Type) := SetOf E → E → Nat
def level (s : Score E) (k : Nat) (f : E) :=
  ∃ S, S f ∧ ∀ x, S x → k ≤ s S x
def stripped (s : Score E) (e : E) (k : Nat) (f : E) :=
  ∃ S, S f ∧ ¬S e ∧ ∀ x, S x → k ≤ s S x

/- Changed witnesses all contain the key. In one orientation the key
   lies in a unique maximal balanced clique. Its two endpoint-deleted
   faces extend without it, so the other affected edges have a common
   key-free witness W of level r. -/
structure Shield (s : Score E) (e : E) (r : Nat) (W : SetOf E) : Prop where
  mono : ∀ S T, sub S T → ∀ x, s S x ≤ s T x
  top : ∀ S, s S e ≤ r
  attains : level s r e
  off : ¬W e
  safe : ∀ f, W f → r ≤ s W f
  localScore : ∀ S f, f ≠ e → ¬W f → s S f = s (drop S e) f

variable {s t : Score E} {W Z : SetOf E}
theorem key (h : Shield s e r W) : level s k e ↔ k ≤ r := by
  constructor
  · rintro ⟨S,p,q⟩; exact Nat.le_trans (q _ p) (h.top S)
  · intro l
    obtain ⟨S,p,q⟩ := h.attains
    exact ⟨S,p,fun x m => Nat.le_trans l (q x m)⟩

theorem strip (h : Shield s e r W) {f : E} (n : f ≠ e) :
    level s k f ↔ stripped s e k f := by
  constructor
  · rintro ⟨S,p,q⟩
    by_cases m : S e
    · have b := Nat.le_trans (q _ m) (h.top S)
      refine ⟨union (drop S e) W,.inl ⟨p,n⟩,fun a => h.off (a.resolve_left (fun z => z.2 rfl)),?_⟩
      intro x v
      by_cases w : W x
      · exact Nat.le_trans (Nat.le_trans b (h.safe _ w))
          (h.mono W _ (fun _ u => .inr u) x)
      have a := v.resolve_right w
      have l := q _ a.1
      rw [h.localScore _ x a.2 w] at l
      exact Nat.le_trans l (h.mono _ _ (fun _ u => .inl u) x)
    exact ⟨S,p,m,q⟩
  · rintro ⟨S,p,_,q⟩; exact ⟨S,p,q⟩

theorem stable {b : Nat} (h : Shield s e r W) (g : Shield t e b Z)
    (same : ∀ S, ¬S e → ∀ x, S x → s S x = t S x) {f : E} (n : f ≠ e) :
    level s k f ↔ level t k f := by
  rw [strip h n,strip g n]
  constructor
  · rintro ⟨S,v,o,l⟩
    exact ⟨S,v,o,fun x m => (same S o x m) ▸ l x m⟩
  · rintro ⟨S,v,o,l⟩
    exact ⟨S,v,o,fun x m => (same S o x m).symm ▸ l x m⟩

/- At a 1-to-2 triangle substitution, a blocked key has exactly
   one dummy witness. Each auxiliary edge dies before level two.
   Actual flags are the full triangles on enabled sites. -/
open TilePeel TimeTiles
variable {F R : Type} {I : F → E → Prop} {B : Inventory I} {P : SetOf E}
abbrev HostScore (E R : Type) := Score (Sum E R)
def corePart (X : SetOf (Sum E R)) : SetOf E := fun a => X (.inl a)
def base (Y : SetOf E) : SetOf (Sum E R)
  | .inl a => Y a
  | .inr _ => False

structure Switch (B : Inventory I) (P : SetOf E) (s : HostScore E R) : Prop where
  low : ∀ x, 1 ≤ s (fun _ => True) x
  disabled : ∀ X e, ¬ P e → s X (.inl e) ≤ 1
  discard : ∀ X, (∀ x, X x → 2 ≤ s X x) → ∀ z, ¬X (.inr z)
  clean : ∀ Y, sub Y P → ∀ e, Y e → s (base Y) (.inl e) = (B.cells Y e).length

variable {v : HostScore E R}
theorem restrict (h : Switch B P v) (u : 2 ≤ k) {X : SetOf (Sum E R)}
    (q : ∀ x, X x → k ≤ v X x) :
    X = base (corePart X) ∧ Feasible B P 0 k (corePart X) := by
  have aux := h.discard X (fun _ t => Nat.le_trans u (q _ t))
  have eq : X = base (corePart X) := by
    funext x
    cases x with
    | inl => rfl
    | inr z => exact propext ⟨aux _,False.elim⟩
  have l : sub (corePart X) P := by
    intro x m
    apply Classical.byContradiction
    intro n
    have a := h.disabled X x n
    have := q (.inl x) m
    omega
  refine ⟨eq,fun x m => ⟨l x m,?_⟩⟩
  rw [Nat.zero_add,← h.clean _ l x m,←eq]
  exact q _ m

theorem transfer (h : Switch B P v) (u : 2 ≤ k) :
    level v k (.inl e) ↔ Member B P 0 k e := by
  constructor
  · rintro ⟨X,m,q⟩; exact ⟨_,m,(restrict h u q).2⟩
  · rintro ⟨Y,m,g⟩
    refine ⟨base Y,m,?_⟩
    rintro (x|r) l
    · rw [h.clean Y (fun y a => (g y a).1) x l]
      simpa using (g x l).2
    · exact False.elim l

open Online
variable {d p : Nat} {M : Matrix d} {u w : Vec d} {own : F → Node M} {time : E → Nat}
theorem negative (h : Switch B P v) (g : Host M I own time P u w p)
    (a : p ≤ slots d ∨ ¬yes M u w) (x : Sum E R) : level v k x ↔ k ≤ 1 := by
  constructor
  · intro z
    apply Nat.le_of_not_lt
    intro big
    obtain ⟨X,m,q⟩ := z
    cases x with
    | inr r => exact h.discard X (fun _ t => Nat.le_trans big (q _ t)) r m
    | inl i =>
      have f := (transfer h big).mp (show level v k (.inl i) from ⟨X,m,q⟩)
      obtain ⟨Y,l,c⟩ := f
      have j := profile g B a i (c _ l).1 2 k
      rw [decode g.colors,if_pos (Nat.le_refl _)] at j
      have := j.mp ⟨Y,l,c⟩
      omega
  · exact fun b => ⟨fun _ => True,trivial,fun x _ => Nat.le_trans b (h.low x)⟩

theorem answer (h : Switch B P v) (g : Host M I own time P u w (slots d+1))
    (m : Mark I own e (.inl (source d))) : level v 2 (.inl e) ↔ yes M u w := by
  have a := TimeTiles.answer g B m
  rw [decode g.colors,if_pos (Nat.le_refl _)] at a
  exact (transfer h (Nat.le_refl _)).trans a
end FlipPeel
