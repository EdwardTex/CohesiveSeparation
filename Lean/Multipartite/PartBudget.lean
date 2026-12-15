import PartFaces

/- A single physical edge insertion in a multipartite graph.
   No bound on the number or overlap of maximal cliques is assumed. -/
namespace PartBudget
open Part SilentCore Cone DeltaFamily TriangleBlock
variable {V I : Type} {c : V → I} {G H R : Dig V} {u t : I → Nat}
  {x y a b z : V} {j : I} {vs : List V} {n : Nat}

def pair (x y : V) : SetOf V := fun z => z = x ∨ z = y
def clique (G : Dig V) : Family V := fun F => ∀ a b, F a → F b → a ≠ b → G a b
def key (c : V → I) (G : Dig V) (x y : V) (j : I) :=
  fun z => G x z ∧ G y z ∧ c z = j
def gain (c : V → I) (G H : Dig V) (t : I → Nat) :=
  ∃ a b, G a b ∧ truss c H t a b ∧ ¬truss c G t a b

structure Step (G H : Dig V) (x y : V) : Prop where
  symm : Sym H
  fresh : ¬G x y
  pre : Sym G
  edge : H x y
  delta : ∀ a b, H a b ↔ G a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem greatestT : OK c G (truss c G t) t := by
  constructor
  · rintro i j ⟨D,m,h⟩
    exact ⟨_,h.1 _ _ m,h⟩
  constructor
  · rintro i j ⟨D,m,h⟩
    exact h.2.1 _ _ m
  rintro i j ⟨D,m,h⟩ k a b
  exact BlockTools.mono (fun z v => ⟨⟨_,v.1,h⟩,⟨_,v.2.1,h⟩,v.2.2⟩)
    (h.2.2 _ _ m k a b)

theorem lift (e : Step G H x y) (m : truss c G t a b) : truss c H t a b := by
  obtain ⟨D,q,h⟩ := m
  exact ⟨D,q,h.1,fun i j v => (e.delta i j).mpr (.inl (h.2.1 _ _ v)),h.2.2⟩

theorem before (e : Step G H x y) (ne : x ≠ y) :
    clique G = old (clique H) (pair x y) := by
  funext F
  apply propext
  constructor
  · intro w
    exact ⟨fun i j a b h => (e.delta i j).mpr (.inl (w _ _ a b h)),
      fun s => e.fresh (w x y (s _ (.inl rfl)) (s _ (.inr rfl)) ne)⟩
  rintro ⟨w,s⟩ i j a b h
  rcases (e.delta i j).mp (w _ _ a b h) with v|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact v
  · exact (s (fun _ g => g.elim (fun q => q.symm ▸ a) (fun q => q.symm ▸ b))).elim
  exact (s (fun _ g => g.elim (fun q => q.symm ▸ b) (fun q => q.symm ▸ a))).elim

theorem first (e : Step G H x y) (g : gain c G H t) : truss c H t x y := by
  obtain ⟨a,b,_,⟨D,m,h⟩,no⟩ := g
  apply Classical.byContradiction
  intro f
  refine no ⟨D,m,h.1,?_,h.2.2⟩
  intro i j v
  rcases (e.delta i j).mp (h.2.1 _ _ v) with q|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q
  · exact (f ⟨D,v,h⟩).elim
  exact (f ⟨D,h.1 _ _ v,h⟩).elim

/-- A newly live old edge must occur on a triangle using the edit,
    possibly after changing which promoted edge we inspect. -/
theorem cause (e : Step G H x y) (g : gain c G H t) :
    ∃ z, H x z ∧ H y z ∧ (¬truss c G t x z ∨ ¬truss c G t y z) := by
  apply Classical.byContradiction
  intro no
  let D := truss c H t
  have h : OK c H D t := greatestT
  let S := fun a b => G a b ∧ D a b
  have bad (a b z) (v : S a b) (p : D a z) (q : D b z)
      (n : ¬truss c G t a b) : G a z := by
    rcases (e.delta a z).mp (h.2.1 _ _ p) with k|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact k
    · exact (no ⟨b,h.2.1 _ _ v.2,h.2.1 _ _ (h.1 _ _ q),.inl n⟩).elim
    exact (no ⟨b,h.2.1 _ _ (h.1 _ _ q),h.2.1 _ _ v.2,.inr n⟩).elim
  obtain ⟨a,b,p,q,n⟩ := g
  have sym : Sym S := fun _ _ v => ⟨e.pre _ _ v.1,h.1 _ _ v.2⟩
  refine n ⟨S,⟨p,q⟩,sym,fun _ _ v => v.1,?_⟩
  intro i j m k u w
  have oldT : OK c G (truss c G t) t := greatestT
  by_cases l : truss c G t i j
  · have subT : ∀ i j, truss c G t i j → S i j :=
      fun _ _ z => ⟨oldT.2.1 _ _ z,lift e z⟩
    exact BlockTools.mono (fun _ z => ⟨subT _ _ z.1,subT _ _ z.2.1,z.2.2⟩)
      (oldT.2.2 _ _ l _ u w)
  have l' : ¬truss c G t j i := fun z => l (oldT.1 _ _ z)
  exact BlockTools.mono (fun z f => ⟨⟨bad i j z m f.1 f.2.1 l,f.1⟩,
    ⟨bad j i z (sym _ _ m) f.2.1 f.1 l',f.2.1⟩,f.2.2⟩) (h.2.2 _ _ m.2 _ u w)

theorem her : hereditary (clique H) :=
  fun _ _ s f _ _ a b => f _ _ (s _ a) (s _ b)

theorem completeKey (vsAll : ∀ v, v ∈ vs) (e : Step G H x y)
    (m : key c H x y j z) : ∃ F, birth (clique H) (pair x y) F ∧ F z := by
  have h : clique H (put (pair x y) z) := by
    rintro i l ((rfl|rfl)|rfl) ((rfl|rfl)|rfl) ne
    · exact (ne rfl).elim
    · exact e.edge
    · exact m.1
    · exact e.symm _ _ e.edge
    · exact (ne rfl).elim
    · exact m.2.1
    · exact e.symm _ _ m.1
    · exact e.symm _ _ m.2.1
    · exact (ne rfl).elim
  obtain ⟨p,q⟩ := NetDelta.complete her vsAll h
  exact ⟨_,birthIff.mpr ⟨p,fun _ a => q _ (.inl a)⟩,q _ (.inr rfl)⟩

theorem injectKeys (vsAll : ∀ v, v ∈ vs) (e : Step G H x y) (pr : Proper c H)
    (m : Many n (key c H x y j)) : Many n (birth (clique H) (pair x y)) := by
  apply mapMany (fun z F => birth (clique H) (pair x y) F ∧ F z ∧ c z = j) _ _ m
  · intro z v
    obtain ⟨F,p,q⟩ := completeKey vsAll e v
    exact ⟨F,p,p,q,v.2.2⟩
  rintro a b F ⟨p,m,i⟩ ⟨_,w,l⟩
  exact Classical.byContradiction fun ne => pr _ _ (p.1.1 a b m w ne) (i.trans l.symm)

theorem budget (vsAll : ∀ v, v ∈ vs) (e : Step G H x y) (pr : Proper c H)
    (g : gain c G H t) (a : c x ≠ j) (b : c y ≠ j) :
    Many (t j) (birth (clique H) (pair x y)) := by
  have h : OK c H (truss c H t) t := greatestT
  exact injectKeys vsAll e pr (j:=j) (BlockTools.mono
    (fun _ z => ⟨h.2.1 _ _ z.1,h.2.1 _ _ z.2.1,z.2.2⟩)
    (h.2.2 _ _ (first e g) j a b))

theorem required (h : OK c H R t) (p : R x y) (a : c x ≠ j) (b : c y ≠ j)
    (cap : ¬Many (t j+1) (key c H x y j)) (m : key c H x y j z) :
    R x z ∧ R y z := by
  apply Classical.byContradiction
  intro no
  apply cap
  have g := h.2.2 _ _ p _ a b
  have f := BlockTools.addOne z g (fun l => no ⟨l.1,l.2.1⟩)
  exact BlockTools.mono (fun _ q => q.elim (fun e => e.symm ▸ m)
    (fun l => ⟨h.2.1 _ _ l.1,h.2.1 _ _ l.2.1,l.2.2⟩)) f

theorem atMinimum (vsAll : ∀ v, v ∈ vs) (e : Step G H x y) (pr : Proper c H)
    (g : gain c G H t) (a : c x ≠ j) (b : c y ≠ j)
    (cap : ¬Many (t j+1) (birth (clique H) (pair x y))) (m : key c H x y j z) :
    truss c H t x z ∧ truss c H t y z :=
  required greatestT (first e g) a b (fun q => cap (injectKeys vsAll e pr q)) m

/-- On one arm of a mandatory triangle, there are at most two
    candidate endpoint keys. When the distinguishing demand reaches
    the target, the replacement is unavailable and only one remains. -/
def arm (c : V → I) (R : Dig V) (tight : Prop) (x y z : V) :=
  (¬Many 3 (key c R y z (c x))) ∧
  (tight → ¬Many 2 (key c R y z (c x)))

theorem endpoint {tight : Prop} (h : OK c H R u) (m : R y z)
    (a : c x ≠ c y) (b : c x ≠ c z) (v : arm c R tight x y z) :
    u (c x) ≤ 2 ∧ (tight → u (c x) ≤ 1) := by
  have g : Many (u (c x)) (key c R y z (c x)) :=
    h.2.2 _ _ m _ (Ne.symm a) (Ne.symm b)
  exact ⟨Nat.le_of_not_lt (fun n => v.1 (BlockTools.weaken n g)),
    fun d => Nat.le_of_not_lt (fun n => v.2 d (BlockTools.weaken n g))⟩

/-- A guard covers all lower coordinates inside the box, including
    profiles incomparable with t. Outside the box only two endpoint
    keys can remain, and above t at most one can remain. -/
theorem isolate (e : Step G H x y) (pr : Proper c H) (pt : Positive t) (pos : Positive u)
    (high : 2 ≤ n) (a : c x ≠ j) (b : c y ≠ j)
    (dom : ∀ i, t i ≤ n) (cap : ∀ i, c x ≠ i → c y ≠ i →
      ¬Many (t i+1) (key c H x y i))
    (guard : (∀ i, u i ≤ n) → (∃ i, u i < t i) →
      ∀ z, H x z → H y z → truss c G u x z ∧ truss c G u y z)
    (clear : (¬∀ z, H x z → H y z → truss c G u x z ∧ truss c G u y z) →
      u ≠ t →
      ∀ z, key c H x y j z →
        arm c (truss c H u) (t j ≤ u j) x y z ∧ arm c (truss c H u) (t j ≤ u j) y x z)
    (g : gain c G H u) : u = t := by
  apply Classical.byContradiction
  intro ne
  have h : OK c H (truss c H u) u := greatestT
  have m := first e g
  have outer (i) (v : c x ≠ i) (w : c y ≠ i) : u i ≤ t i := by
    apply Nat.le_of_not_lt
    intro f
    apply cap i v w
    exact BlockTools.weaken f (BlockTools.mono
      (fun _ z => ⟨h.2.1 _ _ z.1,h.2.1 _ _ z.2.1,z.2.2⟩) (h.2.2 _ _ m _ v w))
  have zone : ¬∀ z, H x z → H y z → truss c G u x z ∧ truss c G u y z := by
    intro guards
    obtain ⟨z,l,r,s⟩ := cause e g
    have v := guards z l r
    exact s.elim (fun q => q v.1) (fun q => q v.2)
  have low (small : ∀ i, u i ≤ n) : ∀ i, t i ≤ u i := fun i =>
    Nat.le_of_not_lt (fun f => zone (guard small ⟨i,f⟩))
  obtain ⟨z,v,w,l⟩ := Part.get (pos j) (h.2.2 _ _ m _ a b)
  have f := clear zone ne z ⟨h.2.1 _ _ v,h.2.1 _ _ w,l⟩
  have ab := pr _ _ e.edge
  have left := endpoint h w ab (fun eq => a (eq.trans l)) f.1
  have right := endpoint h v (Ne.symm ab) (fun eq => b (eq.trans l)) f.2
  have small (i) : u i ≤ n := by
    by_cases q : c x = i
    · exact q ▸ Nat.le_trans left.1 high
    by_cases r : c y = i
    · exact r ▸ Nat.le_trans right.1 high
    exact Nat.le_trans (outer i q r) (dom i)
  have big := low small
  have two := big j
  apply ne
  funext i
  refine Nat.le_antisymm ?_ (big i)
  by_cases q : c x = i
  · subst i
    exact Nat.le_trans (left.2 two) (pt _)
  by_cases r : c y = i
  · subst i
    exact Nat.le_trans (right.2 two) (pt _)
  exact outer i q r

/-- At a vertex of the distinguishing color only the original and
    a backup can meet the endpoint demand. The backup can be
    disabled by any one of its missing colors. -/
theorem backupArm {tight : Prop} {v : V} (h : OK c H R u) (p : c y ≠ j) (q : c v ≠ j)
    (two : ∀ w, key c R y z (c x) w → w = x ∨ w = v)
    (one : tight → ¬Many (u j) (key c R y v j)) : arm c R tight x y z := by
  constructor
  · intro m
    have s := BlockTools.bound (xs:=[x,v]) m (fun w g => by simpa using two w g)
    simp at s
  intro le m
  have s := BlockTools.single x m (fun w g => (two w g).resolve_right (fun e => by
    subst w
    exact one le (h.2.2 _ _ g.1 j p q)))
  omega

/-- The common neighborhood is a disjoint union of nonempty
    cliques. Groups need not contain all colors or have equal sizes. -/
structure Groups (H : Dig V) (x y : V) (F : Fin n → SetOf V) : Prop where
  has : ∀ i, sub (pair x y) (F i)
  complete : ∀ i, clique H (F i)
  used : ∀ i, ∃ v, F i v ∧ ¬pair x y v
  cover : ∀ z, H x z → H y z → ∃ i, F i z
  separate : ∀ i l a b, F i a → F l b → ¬pair x y a → ¬pair x y b →
    (a = b ∨ H a b) → i = l

variable {F : Fin n → SetOf V} {W : SetOf V}

theorem groupBirths (f : Groups H x y F) (pos : 0 < n) :
    birth (clique H) (pair x y) W ↔ ∃ i, W = F i := by
  have inside (A) (p : clique H A) (u : sub (pair x y) A) (i) (v)
      (a : A v) (b : F i v) (r : ¬pair x y v) : sub A (F i) := by
    intro z m
    by_cases s : pair x y z
    · exact f.has i _ s
    obtain ⟨l,w⟩ := f.cover z
      (p _ _ (u _ (.inl rfl)) m (fun e => s (.inl e.symm)))
      (p _ _ (u _ (.inr rfl)) m (fun e => s (.inr e.symm)))
    have same := f.separate i l v z b w r s
      (Classical.or_iff_not_imp_left.mpr (p v z a m))
    exact same.symm ▸ w
  rw [birthIff]
  constructor
  · rintro ⟨⟨p,t⟩,u⟩
    have q : ∃ v, W v ∧ ¬pair x y v := by
      apply Classical.byContradiction
      intro no
      let i : Fin n := ⟨0,pos⟩
      have s : sub W (F i) := fun v a =>
        f.has i v (Classical.byContradiction (fun b => no ⟨v,a,b⟩))
      obtain ⟨v,m,w⟩ := f.used i
      exact w (Classical.byContradiction fun b => no ⟨v,t _ (f.complete i) s v m,b⟩)
    obtain ⟨v,m,w⟩ := q
    obtain ⟨i,b⟩ := f.cover v
      (p _ _ (u _ (.inl rfl)) m (fun e => w (.inl e.symm)))
      (p _ _ (u _ (.inr rfl)) m (fun e => w (.inr e.symm)))
    have s := inside W p u i v m b w
    exact ⟨i,antisym s (t _ (f.complete i) s)⟩
  rintro ⟨i,rfl⟩
  refine ⟨⟨f.complete i,?_⟩,f.has i⟩
  intro A p u
  obtain ⟨v,m,w⟩ := f.used i
  exact inside A p (comp (f.has i) u) i v (u v m) m w

theorem exactBudget (f : Groups H x y F) (pos : 0 < n) :
    Many n (birth (clique H) (pair x y)) ∧
    ¬Many (n+1) (birth (clique H) (pair x y)) := by
  constructor
  · refine ⟨F,fun i => (groupBirths f pos).mpr ⟨i,rfl⟩,?_⟩
    intro i l e
    obtain ⟨v,m,w⟩ := f.used i
    exact f.separate i l v v m (e ▸ m) w w (.inl rfl)
  intro g
  have b : Many (n+1) (fun _ : Fin n => True) := by
    apply mapMany (fun W i => W = F i) _ (fun _ _ _ u v => u.trans v.symm) g
    intro W m
    obtain ⟨i,s⟩ := (groupBirths f pos).mp m
    exact ⟨i,trivial,s⟩
  have := BlockTools.finite _ b
  omega

theorem lossless (f : Groups H x y F) (pos : 0 < n)
    (ext : ∀ i a, pair x y a →
      ∃ v, ¬F i v ∧ old (clique H) (pair x y) (put (drop (F i) a) v)) :
    ¬loss (clique H) (pair x y) W := by
  intro g
  obtain ⟨m,T,a,b,q,rfl⟩ := (lossIff her).mp g
  obtain ⟨i,rfl⟩ := (groupBirths f pos).mp b
  obtain ⟨v,s,j⟩ := ext i a q
  exact s (m.2 _ j (fun _ w => .inl w) v (.inr rfl)).1

end PartBudget
