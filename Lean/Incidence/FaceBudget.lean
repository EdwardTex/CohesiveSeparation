import FaceOriented

namespace FaceBudget
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Cone
open FaceAnchor (tour)
open FaceGlobal (Actual)
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {P : Family V} {E : SetOf V}
  {p b w d m k a : Nat}

/-- Allow losses and impose the size cap only on the edited link. -/
def Relaxed (p w d m k a : Nat) :=
  ∃ (V : Type) (D : List V) (P : Family V) (E : SetOf V),
    Ground D ∧ num D E=p ∧ FaceShadow.uniform D p P ∧
    bounded D w (link P E) ∧ limit D m (link P E) ∧
    gain P D E (p+d) (p+m) k ∧ ¬Many (a+1) (birth P E)

def Local (w d m k a : Nat) :=
  ∃ (V : Type) (D : List V) (F : Family V), Ground D ∧ hereditary F ∧
    bounded D w F ∧ limit D m F ∧ cert D d m k F ∧ ¬Many (a+1) (maximal F)

theorem forget (u : Actual p w d m k a) : Relaxed p w d m k a := by
  obtain ⟨V,D,P,E,s⟩ := u
  exact ⟨_,D,P,E,s.all,s.edge,s.post,s.width,linkLimit (by rw [s.edge]; exact s.limit),
    s.event,s.price⟩

theorem necessary (r : Relaxed p w d m k a) : Local w d m k a := by
  obtain ⟨V,D,P,E,g,e,h,u,l,t,b⟩ := r
  refine ⟨_,D,link P E,g,FaceLink.down (FaceShadow.her h),u,l,certificate.mp ?_,
    by rw [←FaceLink.count]; exact b⟩
  rw [e]; exact extract (FaceShadow.her h) t

theorem sufficient (hw : 2 ≤ w) (wp : w ≤ p) (hk : 2 ≤ k) (dm : d < m)
    (r : Local w d m k a) : Actual p w d m k a := by
  obtain ⟨V,D,P,g,h,u,l,t,b⟩ := r
  obtain ⟨U,L,Q,A,s,_⟩ := FaceGlobal.promote g h l u hw wp hk t dm b
  exact ⟨U,L,Q,A,s⟩

theorem transfer (hw : 2 ≤ w) (wp : w ≤ p) (wb : w ≤ b) (hk : 2 ≤ k) (dm : d < m) :
    Relaxed p w d m k a ↔ Actual b w d m k a :=
  ⟨fun t => sufficient hw wb hk dm (necessary t),
    fun t => forget (sufficient hw wp hk dm (necessary (forget t)))⟩

/-- Order every edge by a common vertex order, preserving the entire
    family of faces. -/
theorem orient (g : Ground D) (h : FaceShadow.uniform D 2 P) :
    ∃ G : V → V → Prop, (∀ x y, G x y → ¬G y x) ∧ tour G=P := by
  have f (x : V) := List.mem_iff_get.mp (g.all x)
  let n (x) := (Classical.choose (f x)).val
  have ne (x y) (l : x ≠ y) : n x ≠ n y := by
    intro e
    exact l ((Classical.choose_spec (f x)).symm.trans
      ((congrArg D.get (Fin.ext e)).trans (Classical.choose_spec (f y))))
  let G := fun x y => n x < n y ∧ P (FaceSides.pair x y)
  refine ⟨G,fun x y a b => Nat.lt_asymm a.1 b.1,?_⟩
  funext X; apply propext
  constructor
  · intro t
    apply (h X).mpr
    intro Y l u
    obtain ⟨x,i,_⟩ := gap (A:=nil V) (B:=Y) (D:=D) (by rw [FaceBlocks.zero,l]; decide)
    obtain ⟨y,j,m⟩ := gap (A:=put (nil V) x) (B:=Y) (D:=D) (by rw [FaceSides.one g,l]; decide)
    have z : x ≠ y := fun r => m (.inr r.symm)
    have eq : FaceSides.pair x y=Y := same g (fun _ a => (FaceSides.inside.mp a).elim
      (fun e => e.symm ▸ i) (fun e => e.symm ▸ j)) (by rw [FaceSides.twins g z,l])
    rcases t.1 x y (u _ i) (u _ j) z with q|q
    · exact eq ▸ q.2
    have sym : FaceSides.pair y x=FaceSides.pair x y := by
      funext v; simp only [FaceSides.inside,or_comm]
    rw [←eq,←sym]; exact q.2
  intro t
  have ok (x y) (i : X x) (j : X y) : P (FaceSides.pair x y) :=
    FaceShadow.her h _ _ (fun _ a => (FaceSides.inside.mp a).elim
      (fun e => e.symm ▸ i) (fun e => e.symm ▸ j)) t
  exact ⟨fun x y i j l => (Nat.lt_or_gt_of_ne (ne x y l)).imp
    (fun v => ⟨v,ok _ _ i j⟩) (fun v => ⟨v,ok _ _ j i⟩),
    fun x y z i _ l u v => ⟨Nat.lt_trans u.1 v.1,ok _ _ i l⟩⟩

theorem graph (t : Actual 2 2 d m k a) : FaceOriented.Actual d m k a := by
  obtain ⟨V,D,P,E,s⟩ := t
  obtain ⟨G,h,f⟩ := orient s.all s.post
  subst P
  exact ⟨V,D,G,E,s.all,h,s.edge,FaceOriented.arc s.all h s.edge s.present,
    s.limit,s.event,s.save,s.price⟩

theorem oriented (t : FaceOriented.Actual d m k a) : Local 3 d m k a := by
  obtain ⟨V,D,G,E,s⟩ := t
  obtain ⟨U,L,F,g,u,l,c,r⟩ := FaceOriented.reverse s.all s.asym s.edge
    (linkLimit (by rw [s.edge]; exact s.limit)) s.event s.price
  obtain ⟨h,w⟩ := FaceOriented.width g u
  exact ⟨_,L,F,g,h,w,l,c,r⟩

theorem sandwich (hk : 2 ≤ k) (dm : d < m) (wp : 2 ≤ p) (wb : 3 ≤ b) :
    (Actual p 2 d m k a → FaceOriented.Actual d m k a) ∧
    (FaceOriented.Actual d m k a → Actual b 3 d m k a) :=
  ⟨fun t => graph ((transfer (by decide) wp (by decide) hk dm).mp (forget t)),
    fun t => sufficient (by decide) wb hk dm (oriented t)⟩

/-- A lower bound proved in the capped, loss-free model still excludes
    cheaper promotions with losses at any larger arity. -/
theorem exact (hw : 2 ≤ w) (wp : w ≤ p) (wb : w ≤ b) (hk : 2 ≤ k) (hq : 0 < m)
    (z : FaceExact.Exact p w d m k a) :
    Actual b w d (d+m) k a ∧ ¬Relaxed b w d (d+m) k (a-1) := by
  obtain ⟨y,n⟩ := FaceGlobal.exact hw wp hk hq z
  exact ⟨(transfer hw wp wb hk (by omega)).mp (forget y),
    fun t => n ((transfer hw wb wp hk (by omega)).mp t)⟩

end FaceBudget
