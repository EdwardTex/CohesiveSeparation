import BiCoreBoundary

namespace SparseIce
open DeltaFamily BiThreshold BiLoss BiBoundary ButterflyBlock Cone BlockTools
variable {R C : Type} {G H : Mat R C} {x : R} {y : C} {d k : Nat}

-- Above d every surviving row would use every neighbour. One
-- neighbour sees no other row of degree above d.
def guard (H : Mat R C) (d : Nat) :=
  ∀ i, Many (d+1) (H i) → ∃ j, H i j ∧
    ¬Many (d+1) (fun v => H i v ∧ v ≠ j) ∧
    ∀ u, H u j → Many (d+1) (H u) → u = i

theorem high {a b : Nat} {L : SetOf R} {T : SetOf C}
    (g : guard H d) (ha : d < a) (hb : 2 ≤ b) (h : good H a b L T) :
    ∀ i, ¬ L i := by
  intro i hi
  have deg : ∀ u, L u → Many (d+1) (H u) :=
    fun u t => weaken ha (mono (fun _ z => z.2) (h.1 u t))
  obtain ⟨j,_,cap,solo⟩ := g i (deg i hi)
  have live : T j := Classical.byContradiction fun out => cap
    (weaken ha (mono (fun v t => ⟨t.2,fun e => out (e ▸ t.1)⟩) (h.1 i hi)))
  have := BlockTools.single i (h.2 _ live) (fun u q => solo _ q.2 (deg u q.1))
  omega

theorem fixed {a b : Nat} (g : guard H d) (f : guard (BiLoss.flip H) d)
    (old : good G d d (fun _ => True) (fun _ => True))
    (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ changed G H a b := by
  intro c
  obtain ⟨L,T,p,no⟩ := c
  by_cases u : d < a
  · have dead := high g u hb p
    have empty : ∀ j, ¬T j := by
      intro j t
      have := BlockTools.empty (p.2 _ t) (fun i z => dead i z.1)
      omega
    exact no ⟨(fun _ => False),(fun _ => False),⟨by simp,by simp⟩,dead,empty⟩
  by_cases v : d < b
  · have dead := high (L:=T) (T:=L) f v ha ⟨p.2,p.1⟩
    have empty : ∀ i, ¬L i := by
      intro i t
      have := BlockTools.empty (p.1 _ t) (fun j z => dead j z.1)
      omega
    exact no ⟨(fun _ => False),(fun _ => False),⟨by simp,by simp⟩,empty,dead⟩
  exact no ⟨_,_,⟨fun i t => weaken (by omega) (old.1 i t),
    fun j t => weaken (by omega) (old.2 j t)⟩,fun _ _ => trivial, fun _ _ => trivial⟩

-- Only cells on actual new butterflies need protection.
theorem safeLevel (exp : Many k (fly (add G x y) x y) →
    ∀ i j z, G i j → fly (add G x y) i j z → ¬fly G i j z → atLevel G k i j) :
    ¬ gain G x y k := by
  intro h
  have protect := exp (necessary h).1
  obtain ⟨i,j,g,⟨D,f,t⟩,no⟩ := h
  let S := fun a b => atLevel G k a b ∨ (D a b ∧ G a b)
  refine no ⟨S,⟨fun _ _ p => p.elim (levelGood.1 _ _) And.right,?_⟩,.inr ⟨t,g⟩⟩
  intro a b p
  by_cases old : atLevel G k a b
  · have lift : ∀ u v, atLevel G k u v → S u v := fun _ _ r => .inl r
    exact mono (fun _ q => flySub lift q) (levelGood.2 _ _ old)
  obtain ⟨l,r⟩ := p.resolve_left old
  apply mono _ (f.2 _ _ l)
  intro z q
  have s := Classical.byContradiction fun n => old (protect _ _ _ r (flySub f.1 q) n)
  exact ⟨q.1,q.2.1,.inr ⟨q.2.2.1,s.2.2.1⟩,.inr ⟨q.2.2.2.1,s.2.2.2.1⟩,
    .inr ⟨q.2.2.2.2,s.2.2.2.2⟩⟩

theorem enters (h : Many k (fly (add G x y) x y))
    (protectedCells : ∀ z, fly (add G x y) x y z → fly (atLevel G k) x y z) :
    atLevel (add G x y) k x y := by
  let S := add (atLevel G k) x y
  have lift : ∀ i j, atLevel G k i j → S i j := fun _ _ t => .inl t
  refine ⟨S,⟨?_,?_⟩,.inr ⟨rfl,rfl⟩⟩
  · exact fun i j e => e.imp (levelGood.1 _ _) id
  rintro i j (t|⟨rfl,rfl⟩)
  · exact mono (fun _ z => flySub lift z) (levelGood.2 _ _ t)
  exact mono (fun z t => flySub lift (protectedCells z t)) h

end SparseIce
