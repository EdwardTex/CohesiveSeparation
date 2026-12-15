import ColorGraph

namespace ColorLayer
open DeltaFamily ColorCount Mass
open scoped Classical
variable {V I J : Type} {P : Family V} {E X Y F : SetOf V}
  {M : Model V I J} {L : List (SetOf V)} {q : Nat} {x y z : V}

/-- Hypotheses for counting facets through a new object. -/
structure Layout (M : Model V I J) (P : Family V) (E : SetOf V)
    (L : List (SetOf V)) (q : Nat) : Prop where
  h : hereditary P
  d : FaceCount.Ground M.D
  cover : ∀ F, birth P E F ↔ F ∈ L
  low : slack M E q

def missed (M : Model V I J) (P : Family V) (E X : SetOf V) :=
  live M P X ∧ sub E X ∧ ¬seed M P E X

structure Least (M : Model V I J) (P : Family V) (E : SetOf V)
    (L : List (SetOf V)) (X : SetOf V) : Prop where
  bad : missed M P E X
  least : ∀ Y, missed M P E Y → num L (sub X) ≤ num L (sub Y)

theorem minimize {X : SetOf V} (L : List (SetOf V)) (b : missed M P E X) :
    ∃ Y, Least M P E L Y := by
  by_cases t : ∀ Y, missed M P E Y → num L (sub X) ≤ num L (sub Y)
  · exact ⟨X,b,t⟩
  obtain ⟨Y,u⟩ := Classical.not_forall.mp t
  obtain ⟨m,v⟩ := Classical.not_imp.mp u
  have := Nat.lt_of_not_ge v
  exact minimize L m
termination_by num L (sub X)

def used (M : Model V I J) (P : Family V) (X : SetOf V) (z : V) :=
  ∃ j W, sub X W ∧ active M P (live M P) j W ∧ W z

def varies (M : Model V I J) (P : Family V) (L : List (SetOf V)) (X : SetOf V) (z : V) :=
  used M P X z ∧ ∃ F ∈ L, sub X F ∧ ¬F z

def slot (M : Model V I J) (E X : SetOf V) (i : I) := part M.c (FaceCount.rest X E) i

def single (X : SetOf V) (x : V) (F : SetOf V) :=
  ¬F x ∧ sub (drop X x) F

theorem Least.object (b : Least M P E L X) : obj M X := (greatest _ b.bad.1).2.1

theorem notTogether (a : Layout M P E L q) (b : Least M P E L X) :
    ¬P (fun z => X z ∨ used M P X z) := by
  intro w
  obtain ⟨m,i⟩ := NetDelta.complete a.h a.d.all w
  have f := fun z (t : X z) => i z (.inl t)
  refine b.bad.2.2 ⟨b.object,_,birthIff.mpr ⟨m,comp b.bad.2.1 f⟩,f,?_⟩
  intro j
  apply BlockTools.mono _ ((greatest _ b.bad.1).2.2 j)
  intro W v
  exact ⟨v.1,fun _ u => i _ (.inr ⟨j,W,v.1,v.2,u⟩),v.2.2.1⟩

theorem through (a : Layout M P E L q) (b : Least M P E L X) :
    ∃ F ∈ L, sub X F := by
  obtain ⟨m,i⟩ := NetDelta.complete a.h a.d.all (greatest _ b.bad.1).1
  exact ⟨_,(a.cover _).mp (birthIff.mpr ⟨m,comp b.bad.2.1 i⟩),i⟩

theorem variation (a : Layout M P E L q) (b : Least M P E L X) :
    ∃ z, varies M P L X z := by
  obtain ⟨F,m,i⟩ := through a b
  apply Classical.byContradiction
  intro no
  apply notTogether a b
  apply a.h _ F _ ((a.cover F).mpr m).1.1
  rintro z (t|t)
  · exact i z t
  exact Classical.byContradiction fun f => no ⟨z,t,F,m,i,f⟩

theorem varies.outside (v : varies M P L X z) : ¬X z := by
  obtain ⟨F,_,i,n⟩ := v.2
  exact fun h => n (i _ h)

theorem twoThrough (a : Layout M P E L q) (b : Least M P E L X) :
    2 ≤ num L (sub X) := by
  obtain ⟨z,⟨j,W,x,w,p⟩,F,m,i,n⟩ := variation a b
  obtain ⟨r,g⟩ := NetDelta.complete a.h a.d.all w.1
  have u := comp x g
  have v := (a.cover _).mp (birthIff.mpr ⟨r,comp b.bad.2.1 u⟩)
  have l := Mass.one (P:=fun G => sub X G ∧ G z) v ⟨u,g z p⟩
  exact Nat.le_trans (Nat.succ_le_succ l)
    (Mass.strict m i (fun t => n t.2) (fun _ _ t => t.1))

theorem slots (a : Layout M P E L q) (b : Least M P E L X)
    (u : used M P X z) (n : ¬X z) : q ≤ num M.D (slot M E X (M.c z)) := by
  obtain ⟨j,W,x,w,p⟩ := u
  have t : size M.D M.c X (M.c z) + 1 ≤ size M.D M.c W (M.c z) :=
    Mass.strict (a.d.all z) ⟨p,rfl⟩ (fun t => n t.1) (fun _ _ => restrict x _ _ _)
  rw [b.object _,w.2.1 _] at t
  have h := a.low j _ t
  rw [←b.object _,ColorCount.split M.D M.c b.bad.2.1] at h
  exact Nat.le_of_add_le_add_left h

def swapAt (X : SetOf V) (x z : V) := DeltaFamily.put (drop X x) z

theorem swapShape (d : FaceCount.Ground M.D) (o : obj M X)
    (p : X x) (n : ¬X z) (c : M.c x = M.c z) : obj M (swapAt X x z) := by
  intro i
  rw [←o i]
  by_cases t : M.c x = i
  · have eq : part M.c (swapAt X x z) i = DeltaFamily.put (drop (part M.c X i) x) z := by
      apply antisym
      · rintro v ⟨p|p,f⟩
        · exact .inl ⟨⟨p.1,f⟩,p.2⟩
        exact .inr p
      · rintro v (p|p)
        · exact ⟨.inl ⟨p.1.1,p.2⟩,p.1.2⟩
        exact ⟨.inr p,by rw [p,←c,t]⟩
    unfold size
    rw [eq,FaceCount.plus d _ (fun p => n p.1.1)]
    exact FrozenBound.minus d.nd _ _ (d.all x) ⟨p,t⟩
  apply Nat.le_antisymm
  · apply Mass.mono
    rintro v _ ⟨p|p,f⟩
    · exact ⟨p.1,f⟩
    exact (t (c.trans (p ▸ f))).elim
  exact Mass.mono _ (fun _ _ w => ⟨.inl ⟨w.1,fun h => t (h ▸ w.2)⟩,w.2⟩)

/-- With no new single omission, the swap preserves the full set of
    containing facets, and the new object is also a minimizer. -/
theorem exchange (a : Layout M P E L q) (b : Least M P E L X)
    (s : slot M E X (M.c z) x) (u : used M P X z) (n : ¬X z)
    (none : ∀ F ∈ L, single X x F → ¬F z) :
    Least M P E L (swapAt X x z) ∧ ∀ F ∈ L, sub X F → F z := by
  let Y := swapAt X x z
  have back : ∀ F ∈ L, sub Y F → sub X F := by
    intro F m t
    have i : sub (drop X x) F := fun _ p => t _ (.inl p)
    have j := t z (.inr rfl)
    have f : F x := Classical.byContradiction fun h => none F m ⟨h,i⟩ j
    intro v p
    by_cases e : v = x
    · exact e.symm ▸ f
    exact i _ ⟨p,e⟩
  have o : obj M Y := swapShape a.d b.object s.1.1 n s.2
  obtain ⟨j,W,w,t,p⟩ := u
  have g : sub Y W := fun v h => h.elim (fun r => w _ r.1) (fun e => e.symm ▸ p)
  have r : missed M P E Y := by
    refine ⟨t.2.2 Y o g,fun v h => .inl ⟨b.bad.2.1 v h,fun e => s.1.2 (e ▸ h)⟩,?_⟩
    rintro ⟨_,F,l,i,c⟩
    have f := back F ((a.cover F).mp l) i
    exact b.bad.2.2 ⟨b.object,F,l,f,move a.d o b.object i f (less (reflSub _)) c⟩
  exact ⟨⟨r,fun T h => Nat.le_trans (Mass.mono L back) (b.least T h)⟩,fun F m i =>
    Classical.byContradiction fun h => Nat.not_lt_of_ge (b.least Y r)
      (Mass.strict m i (fun t => h (t _ (.inr rfl))) back)⟩

theorem expose (a : Layout M P E L q) (b : Least M P E L X)
    (v : varies M P L X z) (s : slot M E X (M.c z) x) :
    ∃ F ∈ L, single X x F ∧ F z := by
  apply Classical.byContradiction
  intro no
  obtain ⟨F,m,i,h⟩ := v.2
  exact h ((exchange a b s v.1 v.outside (fun G l g t => no ⟨G,l,g,t⟩)).2 F m i)
end ColorLayer
