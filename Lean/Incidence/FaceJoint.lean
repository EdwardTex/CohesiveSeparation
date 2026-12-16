import FaceOriented

namespace FaceJoint
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Incidence Cone
open FaceThin FaceAdjoin FaceInsert
open FaceBlocks (nil)
open FacePaley (V D R G cost I hit shape)
open FaceAnchor (tour)
open Mass (num)
variable {d k u v : Nat}

def C : Family V := fun T => T ∈ R
def P := tour G
def F := join P 3
def H := join F 3
def L := domain (domain D 3) 3
def E := mark (mark (nil V) (0 : Fin 3)) (0 : Fin 3)

theorem rows (d : Nat) : Rows D P C d 3 (cost (3-d)) := by
  rw [P,FacePaley.family]
  refine ⟨fun T i => ⟨⟨T,i,reflSub _⟩,shape.rows T i⟩,?_⟩
  intro X e j
  rw [←e]
  exact shape.capacity X j

def small (d : Nat) (x : V) := decide (x.val < d+1)
def check (d : Nat) := ((D.filter (small d)).length=d+1 ∧
  (D.filter (small d)).all (hit 0)=true ∧
  (I.filter (fun i => (D.filter (small d)).all (hit i))).length=cost (3-(d+1)))

set_option maxRecDepth 4096 in
theorem checked : check 0 ∧ check 1 ∧ check 2 := by unfold check; decide +kernel

theorem target (t : check d) :
    ∃ X, num D X=d+1 ∧ occurs C X ∧
      ¬Many (cost (3-(d+1))+1) (above (active P D d 3 k) X) := by
  let X := fun x => small d x=true
  have mem (x) (i : X x) := List.mem_filter.mpr ⟨shape.grd.all x,i⟩
  refine ⟨X,(FaceCycles.count D _).trans t.1,⟨fun x => hit 0 x=true,
    List.mem_map.mpr ⟨0,(FaceBlocks.ground 21).all _,rfl⟩,
    fun x i => List.all_eq_true.mp t.2.1 x (mem x i)⟩,?_⟩
  intro a
  let S := I.filter (fun i => (D.filter (small d)).all (hit i))
  have l : S.length=cost (3-(d+1)) := t.2.2
  have le := BlockTools.bound (xs:=S.map (fun i x => hit i x=true)) a (by
    rintro T ⟨w,b⟩
    have y : P T := w.1
    rw [P,FacePaley.family] at y
    obtain ⟨U,h,z⟩ := y
    have e : T=U := same shape.grd z (w.2.1.trans (shape.rows _ h).symm)
    subst U
    obtain ⟨j,i,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨i,
      List.all_eq_true.mpr (fun x v => b x (List.mem_filter.mp v).2)⟩,rfl⟩)
  rw [List.length_map,l] at le
  omega

/-- Both independent parts have three vertices. The second addition
    needs the first product's support at the next object rank. -/
theorem jointRank (t : check d) (hk : k=cost (3-d)) (hu : u=cost (3-(d+1)))
    (hv : v=cost (3-(d+2))) (pos : 0 < v) (p : 0 < u)
    (small : (3-1)*u < k) (large : k ≤ 3*u) (more : u ≤ 3*v) :
    gain H L E (2+d) 5 k := by
  subst k u v
  rw [show 2+d=d+1+1 by omega]
  have h : hereditary P := FaceAnchor.down
  obtain ⟨X,n,⟨W,w,j⟩,few⟩ := target (k:=cost (3-d)) t
  have a := promoteRows (rows d) p large (rows (d+1)).pay
  have b := promoteRows (rows (d+1)) pos more (rows (d+2)).pay
  have c := promoteRows a p large b.pay
  let i : Fin 3 := 0
  have y := greatestRows (FaceAdjoin.her (FaceAdjoin.her h)) c (mark (mark W i) i)
    ⟨_,_,⟨_,_,w,rfl⟩,rfl⟩
  have r : num L (mark (bare X 3) i)=d+1+1 := by rw [L,marks,blanks,n]
  have z : sub (mark (bare X 3) i) (mark (mark W i) i) :=
    through.mpr ⟨bareSub.mpr j,rfl⟩
  have eq : active P D d 3 (cost (3-d))=C := by
    refine antisym ?_ (greatestRows h (rows d))
    intro T x
    have f := x.1
    rw [P,FacePaley.family] at f
    obtain ⟨U,l,m⟩ := f
    rwa [same shape.grd m (x.2.1.trans (shape.rows _ l).symm)]
  have thin : Thin D (active P D d 3 (cost (3-d))) d (cost (3-d)) (cost (3-(d+1))) X := by
    refine ⟨n,by rw [eq]; exact ⟨_,w,j⟩,p,by omega,by rw [eq]; exact (rows (d+1)).pay,few⟩
  refine ⟨_,⟨⟨FaceAdjoin.her (FaceAdjoin.her h) _ _ z y.1,?_⟩,r⟩,y.2.2 _ r z,?_⟩
  · exact fun a => (through.mp (through.mp a).1).2
  intro f
  exact before h FacePaley.certificate.1 thin i small
    (back (FaceAdjoin.her h) (by omega) f)


def arc := FaceSeries.series (FaceSeries.series G (fun (_ _ : Fin 3) => False))
  (fun (_ _ : Fin 3) => False)

theorem family : tour arc=H := by
  funext X
  exact propext (by rw [arc,FaceOriented.split,FaceOriented.split]; exact Iff.rfl)

theorem shared : L.length=13 ∧ FaceOriented.Update L arc E 2 3 3 21 ∧
    FaceOriented.Update L arc E 1 3 9 21 ∧ FaceOriented.Update L arc E 0 3 21 21 ∧
    Many 21 (birth (tour arc) E) := by
  have x : gain (tour arc) L E (2+2) (2+3) 3 := by
    rw [family]; exact jointRank checked.2.2 rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have y : gain (tour arc) L E (2+1) (2+3) 9 := by
    rw [family]; exact jointRank checked.2.1 rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have z : gain (tour arc) L E (2+0) (2+3) 21 := by
    rw [family]; exact jointRank checked.1 rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have g : Ground L := grd (grd shape.grd _) _
  have h : ∀ a b, arc a b → ¬arc b a := FaceSeries.asym
    (FaceSeries.asym FacePaley.asym (fun _ _ i => i.elim)) (fun _ _ i => i.elim)
  have e : num L E=2 := by rw [E,L,marks,marks,FaceBlocks.zero]
  have l : limit L (2+3) (tour arc) := by
    rw [family]; exact FaceAdjoin.cap (FaceAdjoin.cap FacePaley.certificate.1)
  have save : safe (tour arc) E := by
    rw [family]; exact keep (keep (start P) _ (by decide : 2 ≤ 3)) _ (by decide : 2 ≤ 3)
  have no := FaceGlobal.noLoss FaceAnchor.down (P:=tour arc) (fun _ _ => Iff.rfl) e
    (reflSub _) save
  have price : ¬Many 22 (birth (tour arc) E) := by
    rw [family,E,H,F,FaceAdjoin.count,FaceAdjoin.count]
    intro a
    exact FacePaley.certificate.2.2 (BlockTools.mono (fun _ i => (birthIff.mp i).1) a)
  obtain ⟨T,i,t⟩ := first FaceAnchor.down x
  have edit := FaceOriented.arc g h e (FaceAnchor.down _ _ i t.1)
  exact ⟨by decide,⟨g,h,e,edit,l,x,no,price⟩,⟨g,h,e,edit,l,y,no,price⟩,
    ⟨g,h,e,edit,l,z,no,price⟩,FaceThreeLevels.promotion g h
      (linkLimit (by rw [e]; exact l)) (by rw [e]; exact .inl x)⟩

def sharp (p w d q k a : Nat) :=
  FaceGlobal.Actual p w d (d+q) k a ∧ ¬FaceGlobal.Actual p w d (d+q) k (a-1)

theorem ordinary {p : Nat} (l : 2 ≤ p) :
    sharp p 2 2 1 3 27 ∧ sharp p 2 1 2 9 27 ∧ sharp p 2 0 3 21 21 := by
  obtain ⟨a,b,c⟩ := FaceThreeLevels.ordinary l
  exact ⟨FaceGlobal.exact (by decide) l (by decide) (by decide) a,
    FaceGlobal.exact (by decide) l (by decide) (by decide) b,
    FaceGlobal.exact (by decide) l (by decide) (by decide) c⟩

theorem uniform {p : Nat} (l : 3 ≤ p) :
    sharp p 3 2 1 3 18 ∧ sharp p 3 1 2 9 21 ∧ sharp p 3 0 3 21 21 := by
  obtain ⟨a,b,c⟩ := FaceThreeLevels.uniform l
  exact ⟨FaceGlobal.exact (by decide) l (by decide) (by decide) a,
    FaceGlobal.exact (by decide) l (by decide) (by decide) b,
    FaceGlobal.exact (by decide) l (by decide) (by decide) c⟩

theorem pentagons {p : Nat} (l : 2 ≤ p) (t a : Nat) (hk : 2 ≤ k) (u : k ≤ 5*2^t) :
    FaceGlobal.Actual p 2 (t+a) (t+a+(t+2)) k (5^(t+1)*3^a) :=
  (FaceGlobal.equivalence (by decide) l hk (by omega)).mp (FacePentagons.upper l t a u)

end FaceJoint
