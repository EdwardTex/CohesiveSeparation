import FaceInsert
import FacePentagons

namespace FaceGlobal
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Incidence Cone
open FaceThin FaceAdjoin
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {P Q : Family V} {X E : SetOf V}
  {p r s d m k w a n : Nat}

/-- Short faces below the record size need not agree. -/
def agrees (D : List V) (p : Nat) (P Q : Family V) :=
  ∀ T, p ≤ num D T → (P T ↔ Q T)

theorem graphs (e : agrees D p P Q) (l : p ≤ r) (t : p ≤ s) :
    faces P D r s=faces Q D r s := by
  have same (n) (a : p ≤ n) :
      (fun X => P X ∧ num D X=n)=(fun X => Q X ∧ num D X=n) := by
    funext X; apply propext
    by_cases h : num D X=n
    · exact and_congr_left' (e X (by omega))
    simp [h]
  unfold faces
  rw [same r l,same s t]

theorem change (e : agrees D p P Q) (l : p ≤ r) (t : p ≤ s) :
    gain P D E r s k ↔ gain Q D E r s k := by
  have h : agrees D p (old P E) (old Q E) :=
    fun T b => and_congr_left' (e T b)
  unfold gain
  rw [graphs e l t,graphs h l t]

theorem bound (e : agrees D p P Q) (l : p ≤ s) (u : limit D s P) : limit D s Q := by
  intro X t
  by_cases a : p ≤ num D X
  · exact u _ ((e X a).mpr t)
  omega

theorem births (e : agrees D p P Q) (v : num D E=p) :
    birth P E X ↔ birth Q E X := by
  rw [birthIff,birthIff]
  apply and_congr_left
  intro j
  have l : p ≤ num D X := v ▸ Mass.mono D (fun _ _ => j _)
  have a (T) (t : sub X T) := e T (Nat.le_trans l (Mass.mono D (fun _ _ => t _)))
  exact ⟨fun m => ⟨(e _ l).mp m.1,fun _ i u => m.2 _ ((a _ u).mpr i) u⟩,
    fun m => ⟨(e _ l).mpr m.1,fun _ i u => m.2 _ ((a _ u).mp i) u⟩⟩

theorem noLoss (h : hereditary Q) (e : agrees D p P Q) (v : num D E=p)
    (subP : sub P Q) (f : safe P E) : ∀ Y, ¬loss Q E Y := by
  intro Y t
  obtain ⟨u,T,x,i,j,rfl⟩ := (lossIff h).mp t
  obtain ⟨W,a,b,z⟩ := f _ ((births e v).mpr i) x j
  exact z (u.2 W ⟨subP W a.1,a.2⟩ b)

theorem admissible (g : Ground D) (h : hereditary P) (u : bounded D w P)
    (l : w ≤ p) :
    ∃ Q, FaceShadow.uniform D p Q ∧ sub P Q ∧ agrees D p P Q := by
  let Q := FaceRecode.encode D p (nil V) P
  have e (X) : rest X (nil V)=X :=
    antisym (fun _ t => t.1) (fun _ b => ⟨b,fun j => j.elim⟩)
  refine ⟨Q,FaceRecode.uniformHost,fun X t Y _ i => h _ _ (fun _ j => i _ j.1) t,?_⟩
  intro X a
  unfold Q
  rw [FaceRecode.decode g h u l a,e]

theorem uniformOld (f : FaceShadow.uniform D p P) (e : num D E=p) :
    FaceShadow.uniform D p (old P E) := by
  intro X
  exact ⟨fun a Y n i => ⟨(f X).mp a.1 Y n i,fun v => a.2 (comp v i)⟩,
    fun a => ⟨(f X).mpr (fun Y n i => (a Y n i).1),fun j => (a E e j).2 (reflSub E)⟩⟩

/-- The abstract host is useful even when p is larger than the
    conflict width. The final recording step fills in small faces. -/
structure Site (D : List V) (P : Family V) (E : SetOf V) (p w d m k a : Nat) : Prop where
  all : Ground D
  her : hereditary P
  edge : num D E=p
  width : bounded D w P
  limit : FaceLink.limit D (p+m) P
  event : gain P D E (p+d) (p+m) k
  save : safe P E
  price : ¬Many (a+1) (birth P E)

/-- A single physical insertion that changes a pre-existing membership
    bit. Both snapshots are p-uniform clique families. -/
structure Update (D : List V) (P : Family V) (E : SetOf V) (p w d m k a : Nat) : Prop where
  all : Ground D
  edge : num D E=p
  post : FaceShadow.uniform D p P
  prior : FaceShadow.uniform D p (old P E)
  present : P E
  width : bounded D w (FaceLink.link P E)
  limit : FaceLink.limit D (p+m) P
  event : gain P D E (p+d) (p+m) k
  save : ∀ Y, ¬loss P E Y
  price : ¬Many (a+1) (birth P E)

def Actual (p w d m k a : Nat) :=
  ∃ (V : Type) (D : List V) (P : Family V) (E : SetOf V), Update D P E p w d m k a

theorem record (s : Site D P E p w d m k a) (hw : 2 ≤ w) (wp : w ≤ p) :
    ∃ Q, Update D Q E p w d m k a := by
  obtain ⟨Q,u,f,e⟩ := admissible s.all s.her s.width wp
  have same : FaceLink.link P E=FaceLink.link Q E := by
    funext X
    have l : p ≤ num D (union E X) := by
      rw [←s.edge]; exact Mass.mono D (fun _ _ i => .inl i)
    exact propext (and_congr_right' (e _ l))
  obtain ⟨T,l,i⟩ := first s.her s.event
  refine ⟨Q,s.all,s.edge,u,uniformOld u s.edge,f _ (s.her _ _ l i.1),?_,
    bound e (by omega) s.limit,(change e (by omega) (by omega)).mp s.event,
    noLoss (FaceShadow.her u) e s.edge f s.save,fun t => s.price (BlockTools.mono
      (fun _ j => (births e s.edge).mpr j) t)⟩
  rw [←same]
  exact FaceLink.width s.all s.her s.width (by omega)

theorem length (D : List V) (b : Nat) : (domain D b).length=D.length+b := by
  simp [domain,FaceBlocks.both]

theorem next (s : Site D P E p w d m k a) (hw : 2 ≤ w) (hk : 2 ≤ k) (i : Fin k) :
    Site (domain D k) (join P k) (mark E i) (p+1) w d m k a := by
  refine ⟨grd s.all _,FaceAdjoin.her s.her,by rw [marks,s.edge],
    FaceAdjoin.width s.all s.width hw,?_,?_,keep s.save i hk,?_⟩
  · rw [show p+1+m=p+m+1 by omega]; exact FaceAdjoin.cap s.limit
  · rw [show p+1+d=p+d+1 by omega,show p+1+m=p+m+1 by omega]
    exact FaceInsert.raise s.her (by omega) i s.event
  exact fun t => s.price ((FaceAdjoin.count i).mp t)

/-- To preserve an input model it suffices to implement feasible stars
    and adding one independent part. -/
structure Closed (M : (U : Type) → Family U → Prop) : Prop where
  star : ∀ {U} {R : Family U} {A}, M U R → R A → M U (FaceAnchor.cut R A)
  add : ∀ {U} {R : Family U} (b : Nat), M U R → M (U ⊕ Fin b) (join R b)

variable {M : (U : Type) → Family U → Prop}

theorem firstClass (q : Closed M) (model : M V P) (g : Ground D) (h : hereditary P) (l : limit D m P)
    (u : bounded D w P) (hw : 2 ≤ w) (hk : 2 ≤ k)
    (t : cert D d m k P) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U : Type) (L : List U) (Q : Family U) (A : SetOf U), Site L Q A 1 w d m k a ∧ M U Q ∧ L.length ≤ D.length+k := by
  obtain ⟨A,v,X,f,z⟩ := chooseStar g h l hk dm t
  obtain ⟨b,r,c,small,ok⟩ := FaceInsert.chooseSize z.pos z.lt
  let i : Fin b := ⟨0,by omega⟩
  let R := FaceAnchor.cut P A
  have hr : hereditary R := FaceAnchor.restrict h
  have mR : limit D m R := fun _ a => l _ (h _ _ (fun _ j => .inr j) a)
  refine ⟨_,domain D b,join R b,mark (nil _) i,?_,q.add b (q.star model f),by rw [length]; omega⟩
  refine ⟨grd g _,FaceAdjoin.her hr,by rw [marks,FaceBlocks.zero],
    FaceAdjoin.width g (FaceWidthPort.pinWidth h u) hw,?_,?_,keep (start R) i r,?_⟩
  · rw [Nat.add_comm 1 m]; exact FaceAdjoin.cap mR
  · rw [Nat.add_comm 1 d,Nat.add_comm 1 m]
    exact FaceInsert.initial hr mR z i small ok
  intro y
  apply price
  apply BlockTools.mono _ ((FaceAdjoin.count i).mp y)
  intro W j
  exact ((FaceAnchor.maximalIff h).mp j.1).1

theorem fromLink (q : Closed M) (model : M V P) (g : Ground D) (h : hereditary P) (l : limit D m P)
    (u : bounded D w P) (hw : 2 ≤ w) (hk : 2 ≤ k)
    (t : cert D d m k P) (dm : d < m) (price : ¬Many (a+1) (maximal P))
    (hp : 1 ≤ p) :
    ∃ (U : Type) (L : List U) (Q : Family U) (A : SetOf U), Site L Q A p w d m k a ∧ M U Q ∧ L.length ≤ D.length+p*k := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases x : p=0
    · subst p; simpa using firstClass q model g h l u hw hk t dm price
    obtain ⟨U,L,Q,A,s,c,e⟩ := ih (by omega)
    let i : Fin k := ⟨0,by omega⟩
    exact ⟨_,_,_,_,next s hw hk i,q.add _ c,by rw [length,Nat.succ_mul]; omega⟩

theorem promote (g : Ground D) (h : hereditary P) (l : limit D m P)
    (u : bounded D w P) (hw : 2 ≤ w) (wp : w ≤ p) (hk : 2 ≤ k)
    (t : cert D d m k P) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U : Type) (L : List U) (Q : Family U) (A : SetOf U), Update L Q A p w d m k a ∧ L.length ≤ D.length+p*k := by
  have q : Closed (fun _ _ => True) := ⟨fun _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨U,L,Q,A,s,_,e⟩ := fromLink q trivial g h l u hw hk t dm price (show 1 ≤ p by omega)
  obtain ⟨R,y⟩ := record s hw wp
  exact ⟨U,L,R,A,y,e⟩

theorem equivalence (hw : 2 ≤ w) (wp : w ≤ p) (hk : 2 ≤ k) (dm : d < m) :
    FaceBuild.Realized p w d m k a ↔ Actual p w d m k a := by
  constructor
  · rintro ⟨V,D,E,P,g,e,u,l,b,c,f⟩
    rw [←e] at l
    obtain ⟨U,L,Q,A,s,_⟩ := promote g (FaceLink.down (FaceShadow.her u)) (linkLimit l)
      b hw wp hk (certificate.mp c) dm (by rw [← FaceLink.count]; exact f)
    exact ⟨U,L,Q,A,s⟩
  rintro ⟨V,D,P,E,t⟩
  refine ⟨V,D,E,P,t.all,t.edge,t.post,t.limit,t.width,?_,t.price⟩
  rw [t.edge]
  exact extract (FaceShadow.her t.post) t.event

theorem exact (hw : 2 ≤ w) (wp : w ≤ p) (hk : 2 ≤ k) (dm : 0 < m)
    (t : FaceExact.Exact p w d m k a) :
    Actual p w d (d+m) k a ∧ ¬Actual p w d (d+m) k (a-1) := by
  have pos : 0 < a := by
    obtain ⟨V,D,E,P,g,e,h,l,r,c,f⟩ := t.2
    rw [←e] at l
    obtain ⟨_,⟨W,y⟩,ok,_⟩ := c
    obtain ⟨x,i,s⟩ := ok _ y
    have v : birth P E W := birthIff.mpr ⟨FaceLink.cap g l W i s,x⟩
    by_cases b : a=0
    · subst a
      exact False.elim (f ⟨fun _ => W,fun _ => v,fun _ _ _ => by omega⟩)
    omega
  have e := equivalence (a:=a) (d:=d) hw wp hk (by omega : d < d+m)
  refine ⟨e.mp t.2,fun b => ?_⟩
  have z := (equivalence hw wp hk (by omega : d < d+m)).mpr b
  have u := FaceExact.excludes (b:=a-1) (by rw [Nat.sub_add_cancel pos]; exact t.1) z
  exact u
end FaceGlobal
