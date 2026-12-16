import StarBarrier

namespace StarSplice
open StarBarrier Cone
variable {V : Type} {G H D : V → V → Prop} {a b x y z p : V}
  {S T : V → Prop} {k : Nat}

def both (S T : V → Prop) := fun w => S w ∨ T w
def sub (G H : V → V → Prop) := ∀ v w, G v w → H v w

-- A leaf with one new neighbor can pay for the deleted edge.
theorem pay {P Q : V → Prop} (w : V) (h : Many k P) (f : Q w) (fresh : ¬P w)
    (loss : ∀ u, P u → Q u ∨ u = b) : Many k Q := by
  apply mapMany (fun u v => (P u ∧ u = v) ∨ (u = b ∧ w = v)) _ _ h
  · intro u m
    rcases loss u m with t|e
    · exact ⟨u,t,Or.inl ⟨m,rfl⟩⟩
    · exact ⟨w,f,Or.inr ⟨e,rfl⟩⟩
  · rintro i j v (⟨m,l⟩|⟨m,l⟩) (⟨n,r⟩|⟨n,r⟩)
    · exact l.trans r.symm
    · exact (fresh ((l.trans r.symm) ▸ m)).elim
    · exact (fresh ((r.trans l.symm) ▸ n)).elim
    · exact m.trans n.symm

theorem keep (s : good (add G a b) k S) (g : sub G D)
    (m : S p) (l : p ≠ a) (r : p ≠ b) :
    Many k (fun w => both S T w ∧ D p w) := by
  apply BlockTools.mono _ (s p m)
  rintro w ⟨u,e|⟨e,_⟩|⟨e,_⟩⟩
  · exact ⟨Or.inl u,g _ _ e⟩
  · exact (l e).elim
  · exact (r e).elim

theorem flip (s : good (add G a b) k S) : good (add G b a) k S := by
  intro v m
  apply BlockTools.mono _ (s v m)
  rintro w ⟨u,e|e|e⟩
  · exact ⟨u,Or.inl e⟩
  · exact ⟨u,Or.inr (Or.inr e)⟩
  · exact ⟨u,Or.inr (Or.inl e)⟩

theorem replace (s : good (add G a b) k S) (g : sub G D) (d : a ≠ b)
    (l : S a) (t : T z) (e : D a z) (new : ¬(S z ∧ add G a b a z)) :
    Many k (fun w => both S T w ∧ D a w) := by
  apply pay (b:=b) z (s a l) ⟨Or.inr t,e⟩ new
  rintro w ⟨m,f|⟨_,f⟩|⟨f,_⟩⟩
  · exact Or.inl ⟨Or.inl m,g _ _ f⟩
  · exact Or.inr f
  · exact (d f).elim

theorem reverse {P : V → Prop} (n : Many k (fun w => both T S w ∧ P w)) :
    Many k (fun w => both S T w ∧ P w) :=
  BlockTools.mono (fun _ h => ⟨Or.symm h.1,h.2⟩) n

-- I and K require the same singleton edge ab. If their union minus
-- that switch is quiet, every common neighbor in K must already be in I.
theorem forced (s : good (add G a b) k S) (t : good (add H a b) k T)
    (g : sub G D) (h : sub H D) (d : a ≠ b) (l : S a) (r : S b)
    (q : T z) (e : D a z) (f : D b z) (no : ¬good D k (both S T)) : S z := by
  apply Classical.byContradiction
  intro n
  apply no
  intro v m
  by_cases u : v = a
  · subst v
    exact replace s g d l q e (fun p => n p.1)
  by_cases w : v = b
  · subst v
    exact replace (flip s) g (Ne.symm d) r q f (fun p => n p.1)
  rcases m with i|i
  · exact keep s g i u w
  · exact reverse (keep t h i u w)

-- If each deleted edge has both endpoints supported by the opposite
-- witness, no repair at the center is needed.
theorem disjoint {c d : V} (s : good (add G a b) k S) (t : good (add H c d) k T)
    (g : sub G D) (h : sub H D)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (l : T a) (r : T b) (u : S c) (w : S d) : good D k (both S T) := by
  intro v m
  by_cases i : v = a
  · subst v
    exact reverse (keep t h l ac ad)
  by_cases j : v = b
  · subst v
    exact reverse (keep t h r bc bd)
  rcases m with q|q
  · exact keep s g q i j
  · by_cases zc : v = c
    · subst v
      exact keep s g u i j
    by_cases zd : v = d
    · subst v
      exact keep s g w i j
    exact reverse (keep t h q zc zd)

-- A further edge xp used in I but unavailable in J pays for xz.
theorem center (s : good (add G x y) k S) (t : good (add H x z) k T)
    (g : sub G D) (h : sub H D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (l : S z) (r : T y) (c : T x) (u : S p) (e : D x p)
    (new : ¬add H x z x p) : good D k (both S T) := by
  intro v m
  by_cases i : v = x
  · subst v
    exact reverse (replace t h xz c u e (fun b => new b.2))
  by_cases j : v = y
  · subst v
    exact reverse (keep t h r (Ne.symm xy) yz)
  rcases m with q|q
  · exact keep s g q i j
  · by_cases w : v = z
    · subst v
      exact keep s g l i j
    exact reverse (keep t h q i w)

end StarSplice
