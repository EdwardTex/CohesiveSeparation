import TagCount

namespace TagPartner
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys TagTwin TagLookup TagCount
open FaceBlocks (nil)
open Mass (num)
variable {V I K : Type} {D : List V} {P : Family V} {X W E A : SetOf V}
  {Ω : List (SetOf V)} {x y : V} {d m : Nat} {k : I → Nat} {f : I → SetOf V → K}
  {i : I} {s : SetOf V → SetOf V}

def point (x : V) := put (nil V) x
def moveTo (X : SetOf V) (x y : V) := put (fun z => X z ∧ z ≠ x) y

theorem single (gr : Ground D) (a : Flip s) (x : V) : ∃ y, s (point x)=point y := by
  have v : num D (s (point x))=1 := (a.size gr _).trans (FaceSides.one gr _)
  obtain ⟨y,q,_⟩ := gap (D:=D) (A:=nil V) (B:=s (point x)) (by rw [FaceBlocks.zero,v]; decide)
  exact ⟨y,(FaceBranch.same gr (X:=point y)
    (fun _ t => t.elim False.elim (fun e => e.symm ▸ q)) ((FaceSides.one gr _).trans v.symm)).symm⟩

theorem follows (a : Flip s) (e : s (point x)=point y) (q : X x) : s X y :=
  a.mono (X:=point x) (fun _ t => t.elim False.elim (fun r => r.symm ▸ q))
    y (by rw [e]; exact .inr rfl)

/-- Although the involution can move other vertices, on rows through
    the marked point only its partner matters. -/
theorem row (a : Substitute D P m f x i s) (e : s (point x)=point y)
    (w : P W) (n : num D W=m) (b : W x) (v : sub A W) :
    sub (moveTo A x y) (s W) := by
  have t := a.replace W w n b
  exact fun _ z => z.elim (fun p => t.2.1 _ (v _ p.1) p.2)
    (fun r => r.symm ▸ follows a.toFlip e b)


theorem size (gr : Ground D) (q : A x) (v : ¬A y) :
    num D (moveTo A x y)=num D A := by
  let T := fun z => A z ∧ z ≠ x
  have r : put T x=A := antisym (fun _ u => u.elim And.left (fun e => e.symm ▸ q))
    (fun z t => by by_cases e : z=x; exact .inr e; exact .inl ⟨t,e⟩)
  exact (plus gr T (x:=y) (fun u => v u.1)).trans
    ((plus gr T (x:=x) (fun u => u.2 rfl)).symm.trans (congrArg (num D) r))

theorem avoids (a : Substitute D P m f x i s) (e : s (point x)=point y)
    (w : P W) (n : num D W=m) (b : W x) : ¬ W y :=
  fun v => (a.replace _ w n b).1 (follows a.toFlip (x:=y) (y:=x) (by rw [←e,a.inv]) v)

theorem back (gr : Ground D) (a : Substitute D P m f x i s) (e : s (point x)=point y)
    (w : P W) (n : num D W=m) (ny : ¬A y) (v : sub (moveTo A x y) W) :
    sub A (s W) := by
  have p : s W x := follows a.toFlip (x:=y) (y:=x)
    (by rw [←e,a.inv]) (v _ (.inr rfl))
  have t := a.row W w n
  have l := (a.size gr W).trans n
  have u := row a e t l p (reflSub _)
  rw [a.inv] at u
  have r := FaceBranch.same gr u ((size gr p (avoids a e t l p)).trans (a.size gr W))
  intro z b
  by_cases k : z=x
  · exact k.symm ▸ p
  have j := v _ (.inl ⟨b,k⟩)
  rw [←r] at j
  exact j.elim And.left (fun f => (ny (f ▸ b)).elim)

theorem read (gr : Ground D) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (e : s (point x)=point y)
    (u : E x) (q : X x) :
    survives D P d m k f X ↔ ¬X y ∧ survives D (old P E) d m k f (moveTo X x y) := by
  constructor
  · intro v
    obtain ⟨W,w,l⟩ := witness pos v
    have z := l _ q
    have n := fun t => avoids a e w.1 w.2.1 z (l _ t)
    have t := activeFlip gr h a w
    have r := t.2.2 _ ((size gr q n).trans (Keyed.greatest _ v).1.2) (row a e w.1 w.2.1 z l)
    exact ⟨n,frozen gr h c u (fun b => (a.replace W w.1 w.2.1 z).1 (row a e w.1 w.2.1 z l _ b)) r⟩
  rintro ⟨n,v⟩
  obtain ⟨W,w,l⟩ := witness pos (monotone v)
  exact (activeFlip gr h a w).2.2 _ ((size gr q n).symm.trans (Keyed.greatest _ v).1.2)
    (back gr a e w.1 w.2.1 n l)

theorem restore (q : X x) (n : ¬X y) : moveTo (moveTo X x y) y x=X := by
  apply antisym
  · rintro z (⟨(b|b),v⟩|r)
    · exact b.1
    · exact (v b).elim
    exact r.symm ▸ q
  intro z b
  by_cases t : z=x
  · exact .inr t
  exact .inl ⟨.inl ⟨b,t⟩,fun e => n (e ▸ b)⟩

theorem transport (o : Ground Ω) (C R : Family V)
    (b : ∀ X, C X → X x ∧ ¬X y ∧ R (moveTo X x y)) :
    num Ω C ≤ num Ω R := by
  apply (FaceMass.many o).mp
  apply mapMany (fun X Y => X=moveTo Y y x) _ (fun _ _ _ i j => i.trans j.symm)
    ((FaceMass.many o (P:=C)).mpr (Nat.le_refl _))
  intro X v
  obtain ⟨q,n,t⟩ := b X v
  exact ⟨_,t,(restore q n).symm⟩

theorem counters (gr : Ground D) (o : Ground Ω) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (e : s (point x)=point y)
    (u : E x) (n : ¬E y) :
    let count := fun A => num Ω (above (survives D (old P E) d m k f) A)
    count (point y) = count (point x) + count (moveTo E x y) + num Ω (promoted D P E d m k f) := by
  let T := survives D P d m k f
  let R := survives D (old P E) d m k f
  have ne : x ≠ y := fun b => n (b ▸ u)
  have lift {A W : SetOf V} {x y : V} (l : sub A W) : sub (moveTo A x y) (moveTo W x y) :=
    fun _ b => b.imp_left (fun q => ⟨l _ q.1,q.2⟩)
  have cnt : num Ω (above T E)=num Ω (above R (moveTo E x y)) := by
    apply Nat.le_antisymm
    · apply transport (x:=x) (y:=y) o
      rintro X ⟨v,l⟩
      obtain ⟨b,r⟩ := (read gr h pos c a e u (l _ u)).mp v
      exact ⟨l _ u,b,r,lift l⟩
    apply transport (x:=y) (y:=x) o
    rintro X ⟨v,l⟩
    have z : X y := l _ (.inr rfl)
    have b : ¬X x := by
      intro j
      obtain ⟨W,w,r⟩ := witness pos (monotone v)
      exact avoids a e w.1 w.2.1 (r _ j) (r _ z)
    have q : moveTo X y x x := .inr rfl
    have j := lift (x:=y) (y:=x) l
    rw [restore u n] at j
    exact ⟨z,b,(read gr h pos c a e u q).mpr
      ⟨fun t => t.elim (fun i => i.2 rfl) (Ne.symm ne),by rwa [restore z b]⟩,j⟩
  have z := TagCount.exact (d:=d) gr o h pos c a u
  change num Ω (above R (s (point x))) = num Ω (above R (point x)) +
    num Ω (above R (s E)) + _ at z
  rw [e,←TagCount.copy gr o h pos c a u u,cnt] at z
  exact z
end TagPartner
