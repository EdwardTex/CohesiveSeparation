import BlockTools

namespace EventHistory
open Cone BlockTools
variable {V C : Type} {k q : Nat} {A D : V → Prop} {m : V → V → Nat}
  {sig : V → C} {g y : V}

-- A is the set of common neighbors with old dead spokes. D is the
-- neighborhood of the query center. m always denotes initial weights.
def band (A : V → Prop) (m : V → V → Nat) (q : Nat) (g y : V) :=
  A y ∧ q ≤ m y g

def large (A D : V → Prop) (m : V → V → Nat) (k q : Nat) (g : V) :=
  D g ∧ Many (k-1) (band A m q g)

def pool (A D : V → Prop) (m : V → V → Nat) (k q : Nat) (y : V) :=
  ∃ g, large A D m k q g ∧ band A m q g y

-- Columns seen by A before the first relevant write are copies of
-- initial columns. Every heavy initial entry persists.
structure Columns (A D : V → Prop) (m n : V → V → Nat) : Prop where
  copy : ∀ j, D j → ∃ i, D i ∧ ∀ z, A z → n z j = m z i
  inc : ∀ z j, m z j ≤ n z j

-- First relevant write. All peers have the same fixed signature
-- and the same weights as the marked vertex outside this column.
structure First (A D : V → Prop) (m n : V → V → Nat) (k q : Nat)
    (sig : V → C) (g y : V) : Prop where
  col : Columns A D m n
  target : D g
  row : A y
  near : q ≤ n y g + 1
  peers : Many (k-1) (fun z => A z ∧ z ≠ y ∧ sig z = sig y ∧
    q ≤ n z g ∧ ∀ j, j ≠ g → n z j = n y j)

-- A key is decoded using initial data only.
def Key (A D : V → Prop) (m : V → V → Nat) (k q : Nat)
    (sig : V → C) (c : C) (g : V) :=
  large A D m k q g ∧ (∀ j, large A D m k q j → j = g) ∧
  (∀ z, pool A D m k q z → sig z = c) ∧
  ¬ Many k (pool A D m k q)

variable {n : V → V → Nat}

theorem full {P Q : V → Prop} (h : 1 ≤ k) (p : Many (k-1) P)
    (sub : ∀ z, P z → Q z) (small : ¬Many k Q) :
    ∀ z, Q z → P z := by
  intro z b
  apply Classical.byContradiction
  intro u
  apply small
  exact mono (fun w t => t.elim (fun e => e.symm ▸ b) (sub w))
    (weaken (by omega : k ≤ k-1+1) (addOne z p u))

theorem unique (h : 2 ≤ k)
    (one : Key A D m k q sig c g) (two : Key A D m k q sig d j) :
    c = d ∧ g = j := by
  obtain ⟨f,b,_⟩ := one.1.2
  let i : Fin (k-1) := ⟨0,by omega⟩
  have u : pool A D m k q (f i) := ⟨g,one.1,b i⟩
  exact ⟨(one.2.2.1 _ u).symm.trans (two.2.2.1 _ u),two.2.1 g one.1⟩

theorem decode (h : 2 ≤ k) (s : First A D m n k q sig g y)
    (small : ¬Many k (pool A D m k q)) :
    Key A D m k q sig (sig y) g ∧ q ≤ m y g + 1 ∧ ¬ pool A D m k q y := by
  obtain ⟨i,di,eq⟩ := s.col.copy g s.target
  let P := fun z => A z ∧ z ≠ y ∧ sig z = sig y ∧ q ≤ n z g ∧
    ∀ j, j ≠ g → n z j = n y j
  have sub : ∀ z, P z → band A m q i z := by
    intro z p
    exact ⟨p.1,(eq z p.1) ▸ p.2.2.2.1⟩
  have li : large A D m k q i := ⟨di,mono sub s.peers⟩
  have allP : ∀ z, pool A D m k q z → P z :=
    full (by omega) s.peers (fun z p => ⟨i,li,sub z p⟩) small
  have miss : ¬pool A D m k q y := fun t => (allP _ t).2.1 rfl
  have only : ∀ j, large A D m k q j → j = g := by
    intro j l
    apply Classical.byContradiction
    intro ng
    obtain ⟨a,da,ea⟩ := s.col.copy j l.1
    have high : ∀ z, band A m q j z → q ≤ m y a := by
      intro z p
      have f := (allP z ⟨j,l,p⟩).2.2.2.2 j ng
      rw [← ea y s.row, ← f]
      exact Nat.le_trans p.2 (s.col.inc z j)
    have la : large A D m k q a := by
      refine ⟨da,mono ?_ l.2⟩
      intro z p
      exact ⟨p.1, (ea z p.1) ▸ Nat.le_trans p.2 (s.col.inc z j)⟩
    obtain ⟨f,b,_⟩ := l.2
    exact miss ⟨a,la,s.row,high _ (b ⟨0,by omega⟩)⟩
  have ig := only i li
  subst i
  exact ⟨⟨li,only,fun z p => (allP z p).2.2.1,small⟩,
    (eq y s.row) ▸ s.near,miss⟩

-- Only the equality k = 2*q can escape both static certificates.
theorem boundary (h : 2 ≤ k) (cap : k ≤ 2*q)
    (s : First A D m n k q sig g y)
    (small : ¬Many k (pool A D m k q))
    (noNear : large A D m k q g → q + m y g < k) :
    k = 2*q ∧ Key A D m k q sig (sig y) g := by
  obtain ⟨a,b,_⟩ := decode h s small
  have c := noNear a.1
  exact ⟨by omega,a⟩

end EventHistory
