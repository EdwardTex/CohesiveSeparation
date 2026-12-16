import FaceGlobal
import FaceThreeLevels

namespace FaceOriented
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Cone
open FaceAnchor (tour cut trim together)
open FaceAdjoin (join slot)
open FaceBlocks (left right merge nil)
open FaceSeries (series)
open FaceGlobal (Site)
open Mass (num)
variable {V : Type} {D : List V} {G : V → V → Prop} {P : Family V} {E : SetOf V}
  {d m k a q b : Nat}

/-- A star can exclude vertices, so carry the allowed domain explicitly. -/
def Model (V : Type) (P : Family V) :=
  ∃ (G : V → V → Prop) (U : SetOf V), (∀ x y, G x y → ¬G y x) ∧
    ∀ X, P X ↔ sub X U ∧ tour G X

theorem base (h : ∀ x y, G x y → ¬G y x) : Model V (tour G) :=
  ⟨G,fun _ => True,h,fun _ => ⟨fun v => ⟨fun _ _ => trivial,v⟩,And.right⟩⟩

theorem pin (u : Model V P) (a : P E) : Model V (cut P E) := by
  obtain ⟨G,U,h,f⟩ := u
  obtain ⟨s,t⟩ := (f _).mp a
  refine ⟨trim G E,fun x => U x ∧ together G E x x,fun x y i j => h x y i.1 j.1,?_⟩
  intro X
  change P (union E X) ↔ _
  rw [f]
  constructor
  · rintro ⟨i,z⟩
    obtain ⟨v,l⟩ := (FaceAnchor.physical (X:=X) t).mp z
    exact ⟨fun x j => ⟨i x (.inr j),v x j⟩,l⟩
  exact fun ⟨i,z⟩ => ⟨fun x j => j.elim (s x) (fun v => (i x v).1),
    (FaceAnchor.physical (X:=X) t).mpr ⟨fun x j => (i x j).2,z⟩⟩

theorem split (X : SetOf (V ⊕ Fin b)) :
    tour (series G (fun _ _ => False)) X ↔ tour G (left X) ∧ slot (right X) := by
  constructor
  · intro t
    refine ⟨⟨fun x y i j l => t.1 (.inl x) (.inl y) i j (fun e => l (Sum.inl.inj e)),
          fun x y z => t.2 (.inl x) (.inl y) (.inl z)⟩,?_⟩
    intro x y i j
    exact Classical.byContradiction fun l =>
      (t.1 (.inr x) (.inr y) i j (fun e => l (Sum.inr.inj e))).elim id id
  rintro ⟨p,r⟩
  constructor
  · rintro (x|x) (y|y) i j l
    · exact p.1 x y i j (fun e => l (congrArg Sum.inl e))
    · exact .inl trivial
    · exact .inr trivial
    exact (l (congrArg Sum.inr (r x y i j))).elim
  rintro (x|x) (y|y) (z|z) i j l t s <;> simp only [series] at *
  · exact p.2 x y z i j l t s
  all_goals first | trivial | contradiction

theorem closed : FaceGlobal.Closed Model := by
  refine ⟨pin,?_⟩
  intro U R b t
  obtain ⟨G,W,h,f⟩ := t
  refine ⟨series G (fun _ _ => False),merge W (fun _ => True),
    FaceSeries.asym h (fun _ _ i => i.elim),?_⟩
  intro X
  rw [split,join,f]
  constructor
  · rintro ⟨⟨i,t⟩,r⟩
    refine ⟨?_,t,r⟩
    rintro (x|x) j
    · exact i x j
    trivial
  exact fun ⟨i,t,r⟩ => ⟨⟨fun x => i (.inl x),t⟩,r⟩

theorem isolate (g : Ground D) (t : Model V P) :
    ∃ H : V → V → Prop, (∀ x y, H x y → ¬H y x) ∧ sub P (tour H) ∧
      FaceGlobal.agrees D 2 P (tour H) := by
  obtain ⟨G,U,h,f⟩ := t
  let H := fun x y => G x y ∧ U x ∧ U y
  have s : sub P (tour H) := by
    intro X p
    obtain ⟨i,l⟩ := (f X).mp p
    exact ⟨fun x y a b n => (l.1 x y a b n).imp (fun e => ⟨e,i x a,i y b⟩)
      (fun e => ⟨e,i y b,i x a⟩),
      fun x y z a b c u v => ⟨l.2 x y z a b c u.1 v.1,i x a,i z c⟩⟩
  refine ⟨H,fun x y i j => h x y i.1 j.1,s,fun X l => ⟨s X,?_⟩⟩
  intro r
  have u : sub X U := by
    intro x i
    obtain ⟨y,j,n⟩ := gap (D:=D) (A:=put (nil V) x) (B:=X) (by rw [FaceSides.one g]; omega)
    exact (r.1 x y i j (fun e => n (.inr e.symm))).elim (fun a => a.2.1) (fun a => a.2.2)
  exact (f X).mpr ⟨u,fun x y i j n => (r.1 x y i j n).imp And.left And.left,
    fun x y z i j v e a => (r.2 x y z i j v ⟨e,u x i,u y j⟩ ⟨a,u y j,u z v⟩).1⟩

def erase (G : V → V → Prop) (x y u v : V) := G u v ∧ ¬(u=x ∧ v=y)

theorem arc (g : Ground D) (h : ∀ x y, G x y → ¬G y x) (l : num D E=2) (t : tour G E) :
    ∃ x y, G x y ∧ E=FaceSides.pair x y ∧ tour (erase G x y)=old (tour G) E := by
  obtain ⟨x,i,_⟩ := gap (A:=nil V) (B:=E) (D:=D) (by rw [FaceBlocks.zero,l]; decide)
  obtain ⟨y,j,n⟩ := gap (A:=put (nil V) x) (B:=E) (D:=D) (by rw [FaceSides.one g,l]; decide)
  have e : x ≠ y := fun r => n (.inr r.symm)
  have both : ∃ x y, E x ∧ E y ∧ x ≠ y ∧ G x y := by
    rcases t.1 x y i j e with v|v
    · exact ⟨x,y,i,j,e,v⟩
    exact ⟨y,x,j,i,Ne.symm e,v⟩
  obtain ⟨u,v,b,c,z,r⟩ := both
  have eq : E=FaceSides.pair u v := (same g (fun x a => (FaceSides.inside.mp a).elim
    (fun f => f.symm ▸ b) (fun f => f.symm ▸ c)) (by rw [FaceSides.twins g z,l])).symm
  refine ⟨u,v,r,eq,?_⟩
  funext X; apply propext
  have agree (s : ¬ sub E X) (x y) (p : X x) (q : X y) (a : G x y) : erase G u v x y := by
    refine ⟨a,?_⟩
    rintro ⟨rfl,rfl⟩
    apply s
    rw [eq]
    exact fun w a => (FaceSides.inside.mp a).elim (fun f => f.symm ▸ p) (fun f => f.symm ▸ q)
  constructor
  · intro a
    have no : ¬sub E X := fun s => (a.1 u v (s _ b) (s _ c) z).elim
      (fun j => j.2 ⟨rfl,rfl⟩) (fun j => h u v r j.1)
    exact ⟨⟨fun x y i j ne => (a.1 x y i j ne).imp And.left And.left,
      fun x y z i j k f g => (a.2 x y z i j k (agree no x y i j f) (agree no y z j k g)).1⟩,no⟩
  exact fun ⟨a,no⟩ => ⟨fun x y i j ne => (a.1 x y i j ne).imp (agree no x y i j) (agree no y x j i),
    fun x y z i j k f g => agree no x z i k (a.2 x y z i j k f.1 g.1)⟩


theorem width (g : Ground D) (t : Model V P) : hereditary P ∧ bounded D 3 P := by
  obtain ⟨G,U,_,f⟩ := t
  refine ⟨fun X Y j y => (f X).mpr ⟨comp j ((f Y).mp y).1,
    FaceAnchor.down _ _ j ((f Y).mp y).2⟩,?_⟩
  intro X bad
  by_cases a : sub X U
  · obtain ⟨Y,l,j,n⟩ := FaceTriple.width (G:=G) g X (fun t => bad ((f X).mpr ⟨a,t⟩))
    exact ⟨Y,l,j,fun p => n ((f Y).mp p).2⟩
  obtain ⟨x,b⟩ := Classical.not_forall.mp a
  obtain ⟨i,j⟩ := Classical.not_imp.mp b
  exact ⟨put (nil V) x,by rw [FaceSides.one g]; decide,
    fun y v => v.elim False.elim (fun e => e.symm ▸ i),fun p => j (((f _).mp p).1 _ (.inr rfl))⟩

structure Update (D : List V) (G : V → V → Prop) (E : SetOf V) (d m k a : Nat) : Prop where
  all : Ground D
  asym : ∀ x y, G x y → ¬G y x
  edge : num D E=2
  edit : ∃ x y, G x y ∧ E=FaceSides.pair x y ∧ tour (erase G x y)=old (tour G) E
  limit : FaceLink.limit D (2+m) (tour G)
  event : gain (tour G) D E (2+d) (2+m) k
  save : ∀ Y, ¬loss (tour G) E Y
  price : ¬Many (a+1) (birth (tour G) E)

theorem record (s : Site D P E 2 3 d m k a) (u : Model V P) :
    ∃ G, Update D G E d m k a := by
  obtain ⟨G,h,f,e⟩ := isolate s.all u
  obtain ⟨T,i,l⟩ := first s.her s.event
  refine ⟨G,s.all,h,s.edge,arc s.all h s.edge (f _ (s.her _ _ i l.1)),
    FaceGlobal.bound e (by omega) s.limit,(FaceGlobal.change e (by omega) (by omega)).mp s.event,
    FaceGlobal.noLoss FaceAnchor.down e s.edge f s.save,fun t => s.price (BlockTools.mono
      (fun _ j => (FaceGlobal.births e s.edge).mpr j) t)⟩

def Actual (d m k a : Nat) :=
  ∃ (V : Type) (D : List V) (G : V → V → Prop) (E : SetOf V), Update D G E d m k a

def Local (d m k a : Nat) :=
  ∃ (V : Type) (D : List V) (P : Family V), Ground D ∧ Model V P ∧ limit D m P ∧
    cert D d m k P ∧ ¬Many (a+1) (maximal P)

theorem promote (g : Ground D) (u : Model V P) (l : limit D m P) (hk : 2 ≤ k)
    (t : cert D d m k P) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U : Type) (L : List U) (G : U → U → Prop) (A : SetOf U),
      Update L G A d m k a ∧ L.length ≤ D.length+2*k := by
  obtain ⟨h,w⟩ := width g u
  obtain ⟨U,L,Q,A,s,y,z⟩ := FaceGlobal.fromLink closed u g h l w (by decide) hk t dm price
    (by decide : 1 ≤ 2)
  obtain ⟨H,r⟩ := record s y
  exact ⟨U,L,H,A,r,z⟩

theorem reverse (g : Ground D) (h : ∀ x y, G x y → ¬G y x)
    (v : num D E=2) (l : limit D m (link (tour G) E))
    (t : gain (tour G) D E (2+d) (2+m) k) (r : ¬Many (a+1) (birth (tour G) E)) :
    Local d m k a := by
  obtain ⟨T,i,j⟩ := first FaceAnchor.down t
  obtain ⟨H,U,b,f⟩ := pin (base h) (FaceAnchor.down _ _ i j.1)
  refine ⟨_,D,link (tour G) E,g,⟨H,fun x => ¬ E x ∧ U x,b,?_⟩,l,
    certificate.mp ?_,by rw [←FaceLink.count]; exact r⟩
  · intro X
    change away E X ∧ cut (tour G) E X ↔ _
    rw [f]
    exact ⟨fun ⟨n,u,p⟩ => ⟨fun x i => ⟨n x i,u x i⟩,p⟩,
      fun ⟨z,p⟩ => ⟨fun x i => (z x i).1,fun x i => (z x i).2,p⟩⟩
  rw [v]
  exact extract FaceAnchor.down t

theorem equivalence (hk : 2 ≤ k) (dm : d < m) : Local d m k a ↔ Actual d m k a := by
  constructor
  · rintro ⟨V,D,P,g,u,l,t,r⟩
    obtain ⟨U,L,G,A,s,_⟩ := promote g u l hk t dm r
    exact ⟨U,L,G,A,s⟩
  rintro ⟨V,D,G,E,s⟩
  exact reverse s.all s.asym s.edge (linkLimit (by rw [s.edge]; exact s.limit)) s.event s.price

open FacePaley (cost) in
theorem upper (d : Nat) (p : 0 < q) (hk : 2 ≤ k) (l : k ≤ cost q) :
    Actual d (d+q) k (cost (d+q)) := by
  obtain ⟨V,D,G,g,h,w,c,f⟩ := FaceSeries.upper d p l
  exact (equivalence hk (by omega)).mp ⟨V,D,tour G,g,base h,w,c,f⟩

end FaceOriented
