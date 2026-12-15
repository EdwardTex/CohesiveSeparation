import SilentTruss
namespace SilentAnchors
open SilentCore SilentTruss
variable {V W : Type}

def Common (E : Dig W) (x y z : W) := E x z ∧ E y z
structure Truss (F D : Dig W) : Prop where
  sub : ∀ x y, D x y → F x y
  sym : ∀ x y, D x y ↔ D y x
  valid : ∀ x y, D x y → Five (Common D x y)
def Member (F : Dig W) (x y : W) := ∃ D, Truss F D ∧ D x y

-- R is the permanent subgraph. f embeds the twin vertices into the physical graph.
structure Realizes (G H : Dig V) (F R : Dig W) (f : Twin V → W) : Prop where
  inj : ∀ x y, f x = f y → x = y
  perm : Truss F R
  inner : ∀ x y, F (f x) (f y) ↔ lift G H x y
  center : ∀ x y, F (f x) (f y) → x.1 = y.1 →
    ∀ z, Common F (f x) (f y) z → ∃ t, z = f t
  boundary : ∀ x y, F (f x) (f y) → x.1 ≠ y.1 →
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ t, f t ≠ a ∧ f t ≠ b ∧ f t ≠ c) ∧
      Common R (f x) (f y) a ∧ Common R (f x) (f y) b ∧ Common R (f x) (f y) c ∧
      ∀ z, Common F (f x) (f y) z → (∃ t, z = f t) ∨ z = a ∨ z = b ∨ z = c

variable {G H : Dig V} {F R D : Dig W} {f : Twin V → W}

theorem transport {P : V → Prop} {Q : W → Prop} (g : V → W)
    (push : ∀ x, P x → Q (g x)) (inj : ∀ x y, P x → P y → g x = g y → x = y)
    (m : Five P) : Five Q := by
  obtain ⟨a,b,c,d,e,p,q,r,s,t,ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := m
  exact ⟨g a,g b,g c,g d,g e,push _ p,push _ q,push _ r,push _ s,push _ t,
    fun h => ab (inj _ _ p q h),fun h => ac (inj _ _ p r h),fun h => ad (inj _ _ p s h),
    fun h => ae (inj _ _ p t h),fun h => bc (inj _ _ q r h),fun h => bd (inj _ _ q s h),
    fun h => be (inj _ _ q t h),fun h => cd (inj _ _ r s h),fun h => ce (inj _ _ r t h),
    fun h => de (inj _ _ s t h)⟩

theorem restrict (a : Realizes G H F R f) (tr : Truss F D) :
    Stable G H (fun x y => D (f x) (f y)) := by
  have sub : ∀ x y z, Common D x y z → Common F x y z :=
    fun _ _ _ m => ⟨tr.sub _ _ m.1,tr.sub _ _ m.2⟩
  refine ⟨fun x y m => (a.inner x y).mp (tr.sub _ _ m),fun _ _ => tr.sym _ _,?_,?_⟩
  · intro x y m eq
    classical
    let P := Common D (f x) (f y)
    have h : ∀ z, P z → ∃ t, z = f t :=
      fun z p => a.center x y (tr.sub _ _ m) eq z (sub _ _ _ p)
    let g := fun z => if p : P z then Classical.choose (h z p) else x
    have inv : ∀ z, P z → z = f (g z) := by
      intro z p
      simpa [g,p] using Classical.choose_spec (h z p)
    refine transport g ?_ ?_ (tr.valid _ _ m)
    · intro z p
      rw [← inv z p]
      exact p
    · intro i j p q e
      exact (inv i p).trans ((congrArg f e).trans (inv j q).symm)
  · intro x y m ne
    obtain ⟨u,v,w,_,_,_,_,_,_,_,cover⟩ := a.boundary x y (tr.sub _ _ m) ne
    let P := Common D (f x) (f y)
    have five := tr.valid _ _ m
    have first : ∃ i, P (f i) := by
      apply Classical.byContradiction
      intro none
      refine four (u:=u) (v:=v) (w:=w) (t:=u) ?_ five
      intro z p
      rcases cover z (sub _ _ _ p) with ⟨i,rfl⟩|e|e|e
      · exact (none ⟨i,p⟩).elim
      all_goals simp [e]
    obtain ⟨i,p⟩ := first
    apply Classical.byContradiction
    intro none
    refine four (u:=f i) (v:=u) (w:=v) (t:=w) ?_ five
    intro z q
    rcases cover z (sub _ _ _ q) with ⟨j,rfl⟩|e
    · exact .inl (congrArg f (Classical.byContradiction fun d =>
        none ⟨j,i,q,p,d⟩))
    · exact .inr e

theorem extend (a : Realizes G H F R f) {S : Dig (Twin V)} (st : Stable G H S) :
    Truss F (fun u v => R u v ∨ ∃ x y, u = f x ∧ v = f y ∧ S x y) := by
  let D := fun u v => R u v ∨ ∃ x y, u = f x ∧ v = f y ∧ S x y
  have mono : ∀ u v z, Common R u v z → Common D u v z :=
    fun _ _ _ p => ⟨Or.inl p.1,Or.inl p.2⟩
  have push : ∀ x y z, S x z ∧ S y z → Common D (f x) (f y) (f z) :=
    fun x y z p => ⟨Or.inr ⟨x,z,rfl,rfl,p.1⟩,Or.inr ⟨y,z,rfl,rfl,p.2⟩⟩
  constructor
  · rintro u v (p|⟨x,y,rfl,rfl,m⟩)
    · exact a.perm.sub _ _ p
    · exact (a.inner _ _).mpr (st.sub _ _ m)
  · have sym : ∀ u v, D u v → D v u := by
      rintro u v (p|⟨x,y,rfl,rfl,m⟩)
      · exact .inl ((a.perm.sym _ _).mp p)
      · exact .inr ⟨y,x,rfl,rfl,(st.sym _ _).mp m⟩
    exact fun u v => ⟨sym u v,sym v u⟩
  · rintro u v (p|⟨x,y,rfl,rfl,m⟩)
    · exact transport id (mono u v) (fun _ _ _ _ e => e) (a.perm.valid _ _ p)
    by_cases h : x.1 = y.1
    · exact transport f (push x y) (fun i j _ _ => a.inj i j) (st.central _ _ m h)
    obtain ⟨i,j,q,r,d⟩ := st.cross _ _ m h
    obtain ⟨b,c,e,bc,be,ce,dis,pb,pc,pe,_⟩ :=
      a.boundary _ _ ((a.inner _ _).mpr (st.sub _ _ m)) h
    exact ⟨f i,f j,b,c,e,push _ _ _ q,push _ _ _ r,mono _ _ _ pb,mono _ _ _ pc,mono _ _ _ pe,
      fun k => d (a.inj i j k),(dis i).1,(dis i).2.1,(dis i).2.2,
      (dis j).1,(dis j).2.1,(dis j).2.2,bc,be,ce⟩

theorem equivalence (a : Realizes G H F R f) (h : Host G H) (i : V) :
    Member F (f (i,false)) (f (i,true)) ↔ Core G i := by
  rw [← SilentTruss.transfer h]
  constructor
  · rintro ⟨D,t,m⟩
    exact ⟨_,restrict a t,m⟩
  · rintro ⟨S,st,m⟩
    exact ⟨_,extend a st,Or.inr ⟨_,_,rfl,rfl,m⟩⟩
end SilentAnchors
