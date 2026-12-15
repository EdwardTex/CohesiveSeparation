import Exchange

/- A batch may change both kinds of witnesses at once. Each new witness
   may use a different pivot, bound, and direction of certification. -/
namespace BatchCap
open Incidence Exchange DeltaFamily Cone
variable {A W : Type} {G H : Graph A W} {k : Nat}

structure Edit (G H : Graph A W) : Prop where
  objects : G.obj = H.obj
  edges : G.edge = H.edge

def fresh (G H : Graph A W) (w : W) := H.wit w ∧ ¬G.wit w
def inside (G : Graph A W) (w : W) (S : SetOf A) := ∀ x, G.edge x w → S x

/-- A promotion needs a fresh witness containing a newly live member.
    No inclusion between the old and new solutions is assumed. -/
theorem gain (e : Edit G H) :
    sub (live H k) (live G k) ↔
    ∀ w, fresh G H w → inside H w (live H k) → inside H w (live G k) := by
  refine ⟨fun h _ _ u x a => h _ (u x a),?_⟩
  intro t x l
  let S := fun y => live G k y ∨ live H k y
  have keep (y) (p : live G k y) : G.obj y ∧ Many k (usable G S y) :=
    ⟨(greatest y p).1,BlockTools.mono
      (fun _ q => ⟨q.1,q.2.1,fun _ d => .inl (q.2.2 _ d)⟩) (greatest y p).2⟩
  refine ⟨S,?_,.inr l⟩
  rintro y (p|p)
  · exact keep y p
  by_cases u : live G k y
  · exact keep y u
  refine ⟨e.objects.symm ▸ (greatest y p).1,BlockTools.mono ?_ (greatest y p).2⟩
  intro w q
  have a : G.wit w := Classical.byContradiction fun n =>
    u (t w ⟨q.1,n⟩ q.2.2 y q.2.1)
  exact ⟨a,by rw [e.edges]; exact q.2.1,fun _ d => .inr (q.2.2 _ (by rwa [← e.edges]))⟩

/-- Only old minima on removed witnesses need a local support check. -/
def check (G H : Graph A W) (l : A → Nat) :=
  ∀ x w, fresh H G w → G.edge x w → inside G w (live G (l x)) →
    Many (l x) (usable H (live G (l x)) x)

def table (G : Graph A W) (l : A → Nat) :=
  ∀ x k, live G k x ↔ G.obj x ∧ k ≤ l x

theorem feasible (e : Edit G H) {l : A → Nat} (a : table G l) :
    check G H l ↔ ∀ k, good H k (live G k) := by
  refine ⟨?_,fun h x _ _ d u => (h (l x) x (u x d)).2⟩
  intro t k x p
  obtain ⟨o,b⟩ := (a x k).mp p
  have m : live G (l x) x := (a x _).mpr ⟨o,Nat.le_refl _⟩
  refine ⟨e.objects ▸ o,BlockTools.weaken b (BlockTools.mono
    (P:=usable H (live G (l x)) x)
    (fun _ q => ⟨q.1,q.2.1,fun _ d => lower b _ (q.2.2 _ d)⟩) ?_)⟩
  by_cases r : ∃ w, fresh H G w ∧ G.edge x w ∧ inside G w (live G (l x))
  · obtain ⟨w,f,d,u⟩ := r
    exact t x w f d u
  apply BlockTools.mono _ (greatest x m).2
  intro w q
  have y : H.wit w := Classical.byContradiction fun n =>
    r ⟨w,⟨q.1,n⟩,q.2.1,q.2.2⟩
  exact ⟨y,by rw [← e.edges]; exact q.2.1,fun _ d => q.2.2 _ (by rwa [e.edges])⟩

def anchor (H : Graph A W) (w : W) (L : Nat → SetOf A) :=
  ∃ x r, H.edge x w ∧ cap H x r ∧ L r x

def covered (G H : Graph A W) :=
  ∀ w, fresh G H w → anchor H w (live G) ∨ anchor H w (live H)

/-- On new witnesses, only the post-edit cap is used. Raw counts need
    not be conserved. Old witnesses can be removed arbitrarily. -/
theorem batch (e : Edit G H) {l : A → Nat} (a : table G l) (c : covered G H) :
    (∀ k, live G k = live H k) ↔
    check G H l ∧ ∀ w, fresh G H w → anchor H w (live G) := by
  constructor
  · intro h
    refine ⟨(feasible e a).mpr (fun k => by rw [h k]; exact greatest),?_⟩
    intro w f
    exact (c w f).elim id (fun p => by rw [show live G = live H from funext h]; exact p)
  rintro ⟨t,u⟩ k
  have g := (feasible e a).mp t
  refine antisym (fun _ p => ⟨_,g k,p⟩) ((gain e).mpr ?_)
  intro w f b
  obtain ⟨x,r,d,v,m⟩ := u w f
  have le : k ≤ r := Nat.le_of_not_gt (fun n => below v n (b x d))
  exact fun y i => lower le y (tight (g r) m v f.1 d y i)

/-- Each fresh witness either has a certificate at this level or is blocked.
    Certificates do not have to include any of the lost witnesses. -/
theorem level (e : Edit G H) (yes : W → Prop)
    (cert : ∀ w, fresh G H w → (inside H w (live H k) ↔ yes w)) :
    live G k = live H k ↔ good H k (live G k) ∧
    ∀ w, fresh G H w → yes w → inside H w (live G k) := by
  constructor
  · intro h
    rw [h]
    exact ⟨greatest,fun w f => (cert w f).mpr⟩
  rintro ⟨u,v⟩
  exact antisym (fun _ p => ⟨_,u,p⟩)
    ((gain e).mpr fun w f a => v w f ((cert w f).mp a))

/-- Ignore witnesses requiring a member of a known dead set. -/
theorem effective {x : A} {dead : SetOf A}
    (d : ∀ a, dead a → ¬live H k a)
    (low : ¬Many k (fun w => H.wit w ∧ H.edge x w ∧
      ∀ y, H.edge y w → ¬dead y)) : ¬live H k x :=
  fun p => low (BlockTools.mono (fun _ q =>
    ⟨q.1,q.2.1,fun y t n => d y n (q.2.2 y t)⟩) (greatest x p).2)

/-- Truncating away dead objects preserves this level, including all
    memberships away from the cut. -/
def cut (G : Graph A W) (D : SetOf A) : Graph A W :=
  { G with wit := fun w => G.wit w ∧ ∀ a, G.edge a w → ¬D a }

theorem truncate {D : SetOf A} (d : ∀ a, D a → ¬live G k a) :
    live (cut G D) k = live G k := by
  apply antisym
  · intro x p
    exact ⟨live (cut G D) k,fun y m => ⟨(greatest y m).1,BlockTools.mono
      (fun _ q => ⟨q.1.1,q.2⟩) (greatest y m).2⟩,p⟩
  intro x p
  exact ⟨live G k,fun y m => ⟨(greatest y m).1,BlockTools.mono
    (fun _ q => ⟨⟨q.1,fun a u n => d a n (q.2.2 a u)⟩,q.2⟩) (greatest y m).2⟩,p⟩
end BatchCap
