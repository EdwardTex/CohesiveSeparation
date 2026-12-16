import BlockTools

/- Weighted neighbor core. A cell of weight m supplies keys 0,...,m-1. -/
namespace EventRollback
open Cone BlockTools

variable {V : Type} {k : Nat} {D S L : V → Prop} {W Z : V → V → Nat} {y : V}

def Enough (W : V → V → Nat) (k : Nat) (S : V → Prop) (a : V) :=
  Many k (fun p : V × Nat => S p.1 ∧ p.2 < W a p.1)

def Good (D : V → Prop) (W : V → V → Nat) (k : Nat) (S : V → Prop) :=
  ∀ a, S a → D a ∧ Enough W k S a

def Core (D : V → Prop) (W : V → V → Nat) (k : Nat) (a : V) :=
  ∃ S, Good D W k S ∧ S a

theorem expand {a b : V} (h : Enough W k S a) (m : ∀ v, S v → L v)
    (w : ∀ v, S v → W a v ≤ Z b v) : Enough Z k L b :=
  mono (fun _ p => ⟨m _ p.1, Nat.lt_of_lt_of_le p.2 (w _ p.1)⟩) h

theorem stable (D : V → Prop) (W : V → V → Nat) (k : Nat) :
    Good D W k (Core D W k) := by
  rintro a ⟨S,g,h⟩
  exact ⟨(g _ h).1, expand (g _ h).2 (fun _ p => ⟨S,g,p⟩) (fun _ _ => Nat.le_refl _)⟩

theorem covers {a b : V} (inD : D b) (inc : ∀ v, W a v ≤ W b v)
    (live : Core D W k a) : Core D W k b := by
  refine ⟨fun v => Core D W k v ∨ v = b,?_,.inr rfl⟩
  rintro v (h|rfl)
  · obtain ⟨d,p⟩ := stable D W k v h
    exact ⟨d,expand p (fun _ q => .inl q) (fun _ _ => Nat.le_refl _)⟩
  · exact ⟨inD,expand (stable D W k _ live).2 (fun _ q => .inl q) (fun _ _ => inc _)⟩

-- k-1 peers suffice when each has a second key.
theorem reserve {a : V} (big : 2 ≤ k)
    (copies : Many (k-1) (fun v => S v ∧ 2 ≤ W a v)) : Enough W k S a := by
  obtain ⟨f,p,i⟩ := copies
  let j : Fin (k-1) := ⟨0, by omega⟩
  have one : Many (k-1) (fun z : V × Nat => S z.1 ∧ 2 ≤ W a z.1 ∧ z.2 = 0) :=
    ⟨fun l => (f l,0),fun l => ⟨(p l).1,(p l).2,rfl⟩,
      fun l m e => i _ _ (congrArg Prod.fst e)⟩
  have both := addOne (f j,1) one (fun h => Nat.one_ne_zero h.2.2)
  refine mono ?_ (weaken (by omega : k ≤ k-1+1) both)
  rintro z (rfl | ⟨q,n,r⟩)
  · exact ⟨(p j).1,(p j).2⟩
  · exact ⟨q, by omega⟩

-- A changed cell can affect the source y of a base edit. Other
-- receivers can replace its lost keys by two keys per old peer.
structure Step (D : V → Prop) (W Z : V → V → Nat) (k : Nat) (y : V) : Prop where
  big : 2 ≤ k
  peers : Many (k-1) (fun z => D z ∧ (∀ v, Z y v ≤ Z z v) ∧
    ∀ a, W a y < Z a y → 2 ≤ W a z)
  same : ∀ a v, a ≠ y → v ≠ y → Z a v ≤ W a v

theorem undo (s : Step D W Z k y)
    (repair : Core D Z k y → Enough W k (Core D Z k) y) :
    ∀ a, Core D Z k a → Core D W k a := by
  have g : Good D W k (Core D Z k) := by
    intro a h
    obtain ⟨d,p⟩ := stable D Z k _ h
    refine ⟨d,?_⟩
    by_cases e : a = y
    · subst a
      exact repair h
    by_cases lose : Core D Z k y ∧ W a y < Z a y
    · apply reserve s.big
      exact mono (fun z b => ⟨covers b.1 b.2.1 lose.1,b.2.2 a lose.2⟩) s.peers
    refine expand p (fun _ q => q) ?_
    intro v q
    by_cases eq : v = y
    · subst v
      exact Nat.le_of_not_lt (fun n => lose ⟨q,n⟩)
    exact s.same a v e eq
  exact fun a h => ⟨_,g,h⟩

theorem obstruction (s : Step D W Z k y) (old : Good D W k L)
    (inc : ∀ a v, W a v ≤ Z a v)
    (new : ∃ v, Core D Z k v ∧ ¬ L v)
    (safe : ∀ v, Core D W k v → L v) :
    Core D Z k y ∧ ¬ L y ∧ ∃ v, Core D Z k v ∧ W y v < Z y v := by
  have bad : ¬ (Core D Z k y → Enough W k (Core D Z k) y) := by
    obtain ⟨v,h,n⟩ := new
    exact fun fix => n (safe _ (undo s fix v h))
  have cy : Core D Z k y := Classical.byContradiction fun n =>
    bad (fun h => (n h).elim)
  have plus : Good D Z k L := fun a h =>
    ⟨(old _ h).1,expand (old _ h).2 (fun _ q => q) (fun _ _ => inc _ _)⟩
  refine ⟨cy,fun h => bad (fun _ => expand (old _ h).2
    (fun _ q => ⟨L,plus,q⟩) (fun _ _ => Nat.le_refl _)),?_⟩
  apply Classical.byContradiction
  intro none
  exact bad (fun _ => expand (stable D Z k _ cy).2 (fun _ q => q)
    (fun v q => Nat.le_of_not_lt (fun p => none ⟨v,q,p⟩)))

end EventRollback
