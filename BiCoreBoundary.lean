import BiBoundary

namespace BiThreshold
open DeltaFamily BiBoundary BiLoss ButterflyBlock Cone BlockTools
variable {R C : Type} {a b : Nat} {G H : Mat R C} {x : R} {y : C}
  {L U : SetOf R} {T V : SetOf C}

/- Allow a marked vertex on either shore. -/
def good (G : Mat R C) (a b : Nat) (L : SetOf R) (T : SetOf C) :=
  (∀ i, L i → Many a (fun j => T j ∧ G i j)) ∧
  (∀ j, T j → Many b (fun i => L i ∧ G i j))

def changed (G H : Mat R C) (a b : Nat) :=
  ∃ L T, good H a b L T ∧ ¬ ∃ U V, good G a b U V ∧ DeltaFamily.sub L U ∧ DeltaFamily.sub T V

theorem uses (h : good (add G x y) a b L T)
    (n : ¬ ∃ U V, good G a b U V ∧ DeltaFamily.sub L U ∧ DeltaFamily.sub T V) :
    L x ∧ T y := by
  apply Classical.byContradiction
  intro no
  have inc : ∀ i j, L i → T j → add G x y i j → G i j := by
    intro i j p q t
    exact t.resolve_right (by rintro ⟨rfl,rfl⟩; exact no ⟨p,q⟩)
  apply n
  refine ⟨L,T,⟨?_,?_⟩,reflSub _,reflSub _⟩
  · exact fun i t => mono (fun j u => ⟨u.1,inc i j t u.1 u.2⟩) (h.1 _ t)
  · exact fun j t => mono (fun i u => ⟨u.1,inc i j u.1 t u.2⟩) (h.2 _ t)

theorem preserve (h : good (add G x y) a b L T)
    (s : good G a b U V) (p : U x) (q : V y) :
    good G a b (union U L) (union V T) := by
  constructor
  · intro i z
    by_cases w : U i
    · exact mono (fun _ r => ⟨.inl r.1,r.2⟩) (s.1 _ w)
    · exact mono (fun _ r => ⟨.inr r.1,r.2.resolve_right
        (fun e => w (e.1.symm ▸ p))⟩) (h.1 _ (z.resolve_left w))
  · intro j z
    by_cases w : V j
    · exact mono (fun _ r => ⟨.inl r.1,r.2⟩) (s.2 _ w)
    · exact mono (fun _ r => ⟨.inr r.1,r.2.resolve_right
        (fun e => w (e.2.symm ▸ q))⟩) (h.2 _ (z.resolve_left w))

theorem need (c : changed G (add G x y) a b) :
    ∃ L T, good (add G x y) a b L T ∧ L x ∧ T y := by
  obtain ⟨L,T,h,n⟩ := c
  exact ⟨L,T,h,uses h n⟩

theorem one (m : ¬ G x y) (z : singleBirth (add G x y) x y) :
    changed G (add G x y) a b ↔
    Many a (add G x y x) ∧ Many b (BiLoss.flip (add G x y) y) ∧
    ¬(Many a (G x) ∧ Many b (BiLoss.flip G y)) := by
  have k : add G x y x y := .inr ⟨rfl,rfl⟩
  have h := (unique k).mp z
  constructor
  · rintro ⟨L,T,g,n⟩
    obtain ⟨l,r⟩ := uses g n
    refine ⟨mono (fun _ t => t.2) (g.1 _ l),mono (fun _ t => t.2) (g.2 _ r),?_⟩
    rintro ⟨p,q⟩
    have d : good G a b (BiLoss.flip (add G x y) y) (add G x y x) := by
      constructor
      · intro i t
        apply mono _ p
        intro j u
        exact ⟨.inl u,(h i j t (.inl u)).resolve_right (fun e => m (e.2 ▸ u))⟩
      · intro j t
        apply mono _ q
        intro i u
        change G i y at u
        exact ⟨.inl u,(h i j (.inl u) t).resolve_right (fun e => m (e.1 ▸ u))⟩
    exact n ⟨_,_,preserve g d k k,fun _ t => .inr t,fun _ t => .inr t⟩
  · rintro ⟨p,q,n⟩
    refine ⟨BiLoss.flip (add G x y) y,add G x y x,⟨?_,?_⟩,?_⟩
    · exact fun i u => mono (fun j v => ⟨v,h i j u v⟩) p
    · exact fun j v => mono (fun i u => ⟨u,h i j u v⟩) q
    · rintro ⟨U,V,g,s,t⟩
      exact n ⟨mono (fun _ e => e.2) (g.1 x (s _ k)),mono (fun _ e => e.2) (g.2 y (t _ k))⟩

/- The edited row has a private reservoir of a columns. Each of these
   columns has no other row with degree higher than a. -/
def cap (H : Mat R C) (x : R) (y : C) (a : Nat) :=
  ∀ j, H x j → j ≠ y → ∀ i, H i j → i ≠ x → ¬Many (a+1) (H i)

theorem high (d : cap H x y a) (s : 1 ≤ a) {p q} (u : a < p) (v : 2 ≤ q)
    (h : good H p q L T) : ¬L x := by
  intro l
  have only : ∀ j, (T j ∧ H x j) → j = y := by
    rintro j ⟨t,e⟩
    apply Classical.byContradiction
    intro n
    have g := BlockTools.single x (h.2 j t) (fun i w => Classical.byContradiction
      fun f => d j e n i w.2 f (weaken u (mono (fun _ z => z.2) (h.1 i w.1))))
    omega
  have g := BlockTools.single y (h.1 x l) only
  omega

theorem isolate (d : cap (add G x y) x y a) (s : 1 ≤ a)
    (t : ¬Many (b+1) (BiLoss.flip (add G x y) y))
    {p q} (u : a ≤ p) (v : b ≤ q) (w : 2 ≤ q)
    (c : changed G (add G x y) p q) : p = a ∧ q = b := by
  obtain ⟨L,T,h,l,r⟩ := need c
  have g : p ≤ a := Nat.le_of_not_gt (fun n => high d s n w h l)
  have f : q ≤ b := Nat.le_of_not_gt (fun n => t (weaken n (mono (fun _ z => z.2) (h.2 _ r))))
  omega

/- For an arbitrary interior domain choose the least requested row
   threshold on the target column slice. Lower column slices have a
   common old feasible pair containing the two endpoints. -/
theorem pin {S : Nat → Nat → Prop}
    (d : cap (add G x y) x y a) (s : 1 ≤ a)
    (t : ¬Many (b+1) (BiLoss.flip (add G x y) y))
    (low : good G a (b-1) U V) (e : U x) (f : V y)
    (least : ∀ i, S i b → a ≤ i)
    {p q} (u : S p q) (w : 2 ≤ q)
    (c : changed G (add G x y) p q) : p = a ∧ q = b := by
  obtain ⟨L,T,h,n⟩ := c
  obtain ⟨l,r⟩ := uses h n
  have g : p ≤ a := Nat.le_of_not_gt (fun v => high d s v w h l)
  have z : q ≤ b := Nat.le_of_not_gt (fun v => t (weaken v (mono (fun _ i => i.2) (h.2 _ r))))
  have eq : q = b := by
    apply Classical.byContradiction
    intro ne
    have old : good G p q U V :=
      ⟨fun _ i => weaken g (low.1 _ i),fun _ j => weaken (by omega) (low.2 _ j)⟩
    exact n ⟨_,_,preserve h old e f,fun _ i => .inr i,fun _ j => .inr j⟩
  subst q
  exact ⟨Nat.le_antisymm g (least p u),rfl⟩
end BiThreshold
