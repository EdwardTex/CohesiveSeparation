import FaceMix

namespace FaceColumns
open DeltaFamily Cone FaceMix
open FaceCube (used star join)
variable {V : Type} {C : Family V} {a b c u v x y z : V} {W : SetOf V}

def col (C : Family V) (x y : V) := ∀ W, C W → (W x ↔ W y)
def pair (C : Family V) (x y : V) := fun W => C W ∧ W x ∧ W y
def cell (C : Family V) (x y z : V) := fun W => C W ∧ W x ∧ W y ∧ W z

structure Rules (C : Family V) : Prop where
  few : ¬Many 18 C
  two : ∀ x y, used C x → used C y → Many 5 (pair C x y)
  three : ∀ x y z, occurs3 C x y z → Many 3 (cell C x y z)
  block : ∀ W, C W → ∀ x, used C x → ¬W x → ∃ y z, W y ∧ W z ∧ triple C x y z

theorem rev (f : col C x y) : col C y x := fun W t => (f W t).symm

theorem change (q : triple C x y z) (e : col C x a) (u : used C a) :
    triple C a y z := by
  refine ⟨u,q.2.1,q.2.2.1,?_⟩
  rintro ⟨T,p,i,j,k⟩
  exact ban q p ((e T p).mpr i) j k

theorem ten (r : Rules C) (q : triple C x y z) : Many 10 (star C x) :=
  join (r.two x y q.1 q.2.1) (r.two x z q.1 q.2.2.1)
    (fun _ l p => ban q l.1 l.2.1 l.2.2 p.2.2)
    (fun _ f => ⟨f.1,f.2.1⟩) (fun _ f => ⟨f.1,f.2.1⟩)

/-- Three rows of any one-sided difference are forced by a blocking pair. -/
theorem distance (r : Rules C) (p : C W) (i : W x) (j : ¬W y) (e : used C y) :
    Many 3 (fun T => C T ∧ T x ∧ ¬T y) := by
  obtain ⟨s,t,g,h,q⟩ := r.block W p y e j
  exact BlockTools.mono (fun T f => ⟨f.1,f.2.1,fun a => ban q f.1 a f.2.2.1 f.2.2.2⟩)
    (r.three _ _ _ ⟨W,p,i,g,h⟩)

theorem sameSide (r : Rules C) (q : triple C a b x) (g : triple C a b y)
    (p : C W) (i : W x) : W y := by
  apply Classical.byContradiction
  intro j
  have miss : Many 8 (fun T => C T ∧ ¬T y) :=
    join (r.two _ _ q.1 q.2.1) (distance r p i j g.2.2.1)
      (fun _ l t => ban q l.1 l.2.1 l.2.2 t.2.1)
      (fun _ l => ⟨l.1,ban g l.1 l.2.1 l.2.2⟩) (fun _ t => ⟨t.1,t.2.2⟩)
  exact r.few (join (ten r (swap (flip g))) miss
    (fun _ l t => t.2 l.2) (fun _ t => t.1) (fun _ t => t.1))

theorem third (r : Rules C) (q : triple C a b x) (g : triple C a b y) :
    col C x y :=
  fun _ p => ⟨sameSide r q g p,sameSide r g q p⟩

def cross (C : Family V) (a b c u v : V) :=
  occurs3 C a b u ∧ occurs3 C a b v ∧ occurs3 C a c u ∧ occurs3 C a c v

theorem grid (r : Rules C) (q : triple C a b c) (g : triple C a u v)
    (h : ¬col C b u) (l : ¬col C b v) : cross C a b c u v := by
  have t (z) (j : used C z) (n : ¬col C b z) : occurs3 C a c z :=
    Classical.byContradiction fun f => n (third r (flip q) ⟨q.1,q.2.2.1,j,f⟩)
  exact ⟨Classical.byContradiction fun f => l (rev
      (third r g ⟨g.1,g.2.1,q.2.1,fun ⟨_,p,i,j,k⟩ => f ⟨_,p,i,k,j⟩⟩)),
    Classical.byContradiction fun f => h (rev
      (third r (flip g) ⟨g.1,g.2.2.1,q.2.1,fun ⟨_,p,i,j,k⟩ => f ⟨_,p,i,k,j⟩⟩)),
    t u g.2.1 h,t v g.2.2.1 l⟩

def fork (C : Family V) (a : V) :=
  ∃ b c u v, triple C a b c ∧ triple C a u v ∧ cross C a b c u v

theorem six (r : Rules C) (g : triple C a u v) (i : occurs3 C a b u)
    (j : occurs3 C a b v) : Many 6 (pair C a b) :=
  join (r.three _ _ _ i) (r.three _ _ _ j)
    (fun _ l t => ban g l.1 l.2.1 l.2.2.2 t.2.2.2)
    (fun _ l => ⟨l.1,l.2.1,l.2.2.1⟩) (fun _ l => ⟨l.1,l.2.1,l.2.2.1⟩)

theorem twelve (r : Rules C) (p : fork C a) : Many 12 (star C a) := by
  obtain ⟨b,c,u,v,q,g,i,j,l,m⟩ := p
  exact join (six r g i j) (six r g l m)
    (fun _ s t => ban q s.1 s.2.1 s.2.2 t.2.2)
    (fun _ t => ⟨t.1,t.2.1⟩) (fun _ t => ⟨t.1,t.2.1⟩)

theorem selectPair (r : Rules C) (p : fork C a) (t : triple C a x y) :
    ∃ u v, triple C a u v ∧ cross C a x y u v := by
  obtain ⟨b,c,u,v,q,g,i,j,l,m⟩ := p
  by_cases h : col C x b ∨ col C x c
  · have excl {w z y} (n : col C x z) (f : col C x w)
        (occ : occurs3 C a z y) (conf : triple C a w y) : False := by
      obtain ⟨T,o,s,e,k⟩ := occ
      exact ban conf o s ((f _ o).mp ((n _ o).mpr e)) k
    exact ⟨u,v,g,grid r t g
      (fun f => h.elim (fun n => excl n f j g) (fun n => excl n f m g))
      (fun f => h.elim (fun n => excl n f i (flip g)) (fun n => excl n f l (flip g)))⟩
  exact ⟨b,c,q,grid r t q (fun f => h (.inl f)) (fun f => h (.inr f))⟩

theorem leaf (r : Rules C) (p : fork C a) (t : triple C a x y) : ¬fork C x := by
  obtain ⟨u,v,g,_,_,l,m⟩ := selectPair r p t
  intro f
  exact r.few (join (twelve r f) (six r g l m)
    (fun _ z w => ban t z.1 w.2.1 z.2 w.2.2) (fun _ z => z.1) (fun _ w => w.1))

def near (C : Family V) (a x : V) := col C a x ∨ ∃ y, triple C a x y

theorem center (C : Family V) (a : V) : near C a a := .inl (fun _ _ => Iff.rfl)

theorem side (r : Rules C) (n : ¬fork C a) (q : triple C a b c)
    (g : triple C a x y) : col C b x ∨ col C b y := by
  by_cases f : col C b x
  · exact .inl f
  exact .inr (Classical.byContradiction fun l => n ⟨_,_,_,_,q,g,grid r q g f l⟩)

theorem closed (r : Rules C) (leaves : ∀ x y, triple C a x y → ¬fork C x) :
    region C (near C a) := by
  rintro x y z g (l|⟨b,q⟩)
  · exact .inr ⟨z,change g (rev l) (by
      obtain ⟨W,t,h⟩ := g.1
      exact ⟨W,t,(l _ t).mpr h⟩)⟩
  rcases side r (leaves _ _ q) (swap q) g with e|e
  · exact .inl e
  exact .inr ⟨x,change (swap (flip (swap g))) (rev e) q.1⟩

theorem full (r : Rules C) (q : triple C a x y) (l : ¬fork C x) (w : C W)
    (m : ¬W a) : W x := by
  apply Classical.byContradiction
  intro n
  obtain ⟨u,v,h,k,t⟩ := r.block W w _ q.2.1 n
  exact m ((side r l (swap q) t).elim (fun e => (e _ w).mpr h) (fun e => (e _ w).mpr k))

theorem constant (r : Rules C) (leaves : ∀ x y, triple C a x y → ¬fork C x)
    {T : SetOf V} (w : C W) (p : C T) (i : ¬W a) (j : ¬T a) :
    agree (near C a) W T := by
  rintro x (l|⟨y,q⟩)
  · exact (l W w).symm.trans ((iff_of_false i j).trans (l T p))
  exact iff_of_true (full r q (leaves _ _ q) w i) (full r q (leaves _ _ q) p j)

theorem partition (r : Rules C) (q : triple C a b c) (n : ¬fork C a)
    {T : SetOf V} (w : C W) (p : C T) (i : W a ↔ T a) (j : W b ↔ T b)
    (k : W c ↔ T c) : agree (near C a) W T := by
  rintro x (l|⟨y,g⟩)
  · exact (l _ w).symm.trans (i.trans (l _ p))
  rcases side r n g q with e|e
  · exact (e _ w).trans (j.trans (e _ p).symm)
  exact (e _ w).trans (k.trans (e _ p).symm)

theorem isolated (r : Rules C) (n : ∀ x, ¬fork C x) (q : triple C a b c)
    (w : C W) : (W a ∧ W b ∧ ¬W c) ∨ (W a ∧ ¬W b ∧ W c) ∨ (¬W a ∧ W b ∧ W c) := by
  by_cases i : W a
  · by_cases j : W b
    · exact .inl ⟨i,j,ban q w i j⟩
    exact .inr (.inl ⟨i,j,full r (flip (swap q)) (n _) w j⟩)
  exact .inr (.inr ⟨i,full r q (n _) w i,full r (flip q) (n _) w i⟩)

theorem symmetry (h : near C a b) : near C b a :=
  h.elim (fun l => .inl (rev l)) (fun ⟨y,q⟩ => .inr ⟨y,swap q⟩)

theorem trans (r : Rules C) (n : ∀ x, ¬fork C x)
    (l : near C a b) (m : near C b c) : near C a c := by
  rcases m with j|⟨z,t⟩
  · rcases l with i|⟨y,q⟩
    · exact .inl (fun _ w => (i _ w).trans (j _ w))
    obtain ⟨T,p,h⟩ := q.2.1
    exact .inr ⟨y,swap (change (swap q) j ⟨_,p,(j _ p).mp h⟩)⟩
  exact closed r (fun _ _ _ => n _) b c z t l

end FaceColumns
