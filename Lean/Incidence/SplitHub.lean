import TwinProduct

/- Two different hub indices are public. A row hub has private arms
   to this column, a column hub has private arms to this row. -/
namespace SplitHub
open Cone Online TwinProduct
variable {k d : Nat} {M : Matrix d} {u v : Vec d}

structure Cell (k : Nat) (m : Prop) (l r : Fin k → Prop)
    (i j : Fin k) (s : Slice k) : Prop where
  cross : ∀ a b, s.P a b → m ∧ Many k (triangle s a b)
  left : ∀ a c, s.L a c → (c = i → l a) ∧
    (c ≠ i → Many k (fun b => triangle s a b c))
  right : ∀ b c, s.R b c → (c = j → r b) ∧
    (c ≠ j → Many k (fun a => triangle s a b c))

variable {i j : Fin k} {m : Prop} {l r : Fin k → Prop} {s : Slice k}

theorem spread (h : Cell k m l r i j s) (ne : i ≠ j)
    {a b} (p : s.P a b) : ∀ x y, s.P x y := by
  have atRow := CloneCone.allUsed (h.cross _ _ p).2 i
  have across := (h.right _ _ atRow.2.2).2 ne
  intro x y
  have q := (CloneCone.allUsed across x).1
  have atCol := CloneCone.allUsed (h.cross _ _ q).2 j
  exact (CloneCone.allUsed ((h.left _ _ atCol.2.1).2 ne.symm) y).1

theorem force (h : Cell k m l r i j s) (ne : i ≠ j)
    {a b} (p : s.P a b) : m ∧ (∀ x, l x) ∧ (∀ y, r y) := by
  have tri := fun x y => CloneCone.allUsed (h.cross x y (spread h ne p x y)).2
  exact ⟨(h.cross _ _ p).1,fun x => (h.left _ _ (tri x b i).2.1).1 rfl,
    fun y => (h.right _ _ (tri a y j).2.2).1 rfl⟩

theorem fill (hit : m) (L : ∀ a, l a) (R : ∀ b, r b) :
    Cell k m l r i j (full k) := by
  have t : ∀ a b c, triangle (full k) a b c := fun _ _ _ => ⟨trivial,trivial,trivial⟩
  exact ⟨fun _ _ _ => ⟨hit,id,fun _ => t _ _ _,fun _ _ e => e⟩,
    fun a _ _ => ⟨fun _ => L a,fun _ => ⟨id,fun _ => t _ _ _,fun _ _ e => e⟩⟩,
    fun b _ _ => ⟨fun _ => R b,fun _ => ⟨id,fun _ => t _ _ _,fun _ _ e => e⟩⟩⟩

def existsCross (M : Matrix d) (u v : Vec d) (i j : Fin k) :=
  ∃ a b, ∃ Z : Slice k,
    Cell k (M a b) (ready u a) (ready v b) i j Z ∧ ∃ x y, Z.P x y

theorem product (ne : i ≠ j) : existsCross M u v i j ↔ yes M u v := by
  let o : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  constructor
  · rintro ⟨a,b,Z,c,x,y,p⟩
    obtain ⟨e,f,g⟩ := force c ne p
    exact ⟨a,b,(f o).resolve_left (fun q => q rfl),e,(g o).resolve_left (fun q => q rfl)⟩
  rintro ⟨a,b,x,p,y⟩
  exact ⟨a,b,full k, fill p (fun _ => Or.inr x) (fun _ => Or.inr y),o,o,trivial⟩

-- A shared probe has k-1 permanent keys. Its adjacent row gates
-- require k keys from distinct row vertices or the probe vertex.
structure Probe (k : Nat) (signal : Idx d → Fin k → Prop) where
  row : Idx d → Prop
  bit : Prop
  live : bit → ∃ a, row a
  gates : ∀ a, row a → Many k (fun w : Option (Fin k) =>
    match w with | some x => signal a x | none => bit)

theorem read {signal : Idx d → Fin k → Prop} (big : 2 ≤ k)
    (uniform : ∀ a x y, signal a x → signal a y) :
    (∃ p : Probe k signal, p.bit) ↔ ∃ a x, signal a x := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨a,q⟩ := p.live h
    obtain ⟨f,t,inj⟩ := p.gates a q
    have find : ∀ i, f i = none ∨ ∃ x, signal a x := by
      intro i
      have y := t i
      cases e : f i with
      | none => exact .inl rfl
      | some x => rw [e] at y; exact .inr ⟨x,y⟩
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    refine ⟨a,?_⟩
    rcases find i with x|x
    · rcases find j with y|y
      · have bad := congrArg Fin.val (inj i j (x.trans y.symm))
        exact False.elim (Nat.zero_ne_one bad)
      exact y
    exact x
  rintro ⟨a,x,h⟩
  exact ⟨⟨fun b => b = a, True, fun _ => ⟨a,rfl⟩, by
    rintro _ rfl
    exact ⟨some,fun y => uniform _ x y h,fun _ _ e => Option.some.inj e⟩⟩,trivial⟩

end SplitHub
