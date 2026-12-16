import TagCut

namespace TagHost
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys FaceAdjoin TagProduct
open FaceBlocks (nil left)
open FaceAnchor (cut tour)
open Mass (num)
variable {V U I K L : Type} {D : List V} {N : List U} {P : Family V} {Q H : Family U}
  {E : SetOf U} {d m p w a b B : Nat} {k : I → Nat}
  {f : I → SetOf V → K} {g : I → SetOf U → L}

/-- All faces through the edit retain their incidence order. In each
    demand, equality of keys is both preserved and reflected. -/
def Trace (D : List V) (P : Family V) (f : I → SetOf V → K)
    (N : List U) (Q : Family U) (E : SetOf U) (p : Nat) (g : I → SetOf U → L) :=
  ∃ A, P A ∧ ∃ lift : SetOf V → SetOf U,
    (∀ T, sub E (lift T) ∧ num N (lift T)=num D T+p ∧ (Q (lift T) ↔ cut P A T)) ∧
    (∀ W, Q W → sub E W → ∃ T, lift T=W) ∧
    (∀ X Y, sub (lift X) (lift Y) ↔ sub X Y) ∧
    (∀ i X Y, g i (lift X)=g i (lift Y) ↔ f i X=f i Y)

theorem start {A : SetOf V} (u : P A) :
    Trace D P f D (cut P A) (nil V) 0 f :=
  ⟨A,u,id,fun _ => ⟨fun _ v => v.elim,rfl,Iff.rfl⟩,
    fun W _ _ => ⟨W,rfl⟩,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem grow (r : Trace D P f N Q E p g) (j : Fin b)
    {t : I → Fin b → Fin B} {y : I → SetOf (U ⊕ Fin b) → L × Fin B} (v : labels g t y) :
    Trace D P f (domain N b) (join Q b) (mark E j) (p+1) y := by
  obtain ⟨A,t,l,a,z,u,h⟩ := r
  refine ⟨A,t,fun T => mark (l T) j,?_,?_,?_,?_⟩
  · intro T
    exact ⟨through.mpr ⟨(a T).1,rfl⟩,by rw [marks,(a T).2.1,Nat.add_assoc],
      marked.trans (a T).2.2⟩
  · intro W q i
    obtain ⟨x,n⟩ := through.mp i
    obtain ⟨T,e⟩ := z _ q.1 x
    exact ⟨T,by dsimp; rw [e]; exact (unique q.2 n).symm⟩
  · intro X Y
    exact through.trans (Iff.trans ⟨And.left,fun x => ⟨x,rfl⟩⟩ (u _ _))
  intro i X Y
  rw [v,v,Prod.mk.injEq]
  exact Iff.trans ⟨And.left,fun x => ⟨x,rfl⟩⟩ (h _ _ _)

theorem transfer (r : Trace D P f N Q E p g) (e : FaceGlobal.agrees N p Q H)
    (size : num N E=p) : Trace D P f N H E p g := by
  obtain ⟨A,t,l,a,z,u,h⟩ := r
  refine ⟨A,t,l,fun T => ⟨(a T).1,(a T).2.1,?_⟩,?_,u,h⟩
  · exact (e _ (by rw [(a T).2.1]; omega)).symm.trans (a T).2.2
  intro W v i
  exact z _ ((e _ (by rw [←size]; exact Mass.mono N (fun _ _ => i _))).mpr v) i

structure Site (N : List U) (Q : Family U) (E : SetOf U) (p w d m a : Nat)
    (k : I → Nat) (g : I → SetOf U → L) : Prop where
  all : Ground N
  her : hereditary Q
  edge : num N E=p
  width : bounded N w Q
  limit : FaceLink.limit N (p+m) Q
  event : gain N Q E (p+d) (p+m) k g
  save : safe Q E
  price : ¬Many (a+1) (birth Q E)

structure Update (N : List U) (Q : Family U) (E : SetOf U) (p w d m a : Nat)
    (k : I → Nat) (g : I → SetOf U → L) : Prop where
  all : Ground N
  edge : num N E=p
  present : Q E
  width : bounded N w (link Q E)
  limit : FaceLink.limit N (p+m) Q
  event : gain N Q E (p+d) (p+m) k g
  save : ∀ Y, ¬loss Q E Y
  price : ¬Many (a+1) (birth Q E)

theorem encode (s : Site N Q E p w d m a k g) (hw : 2 ≤ w)
    (h : hereditary H) (u : sub Q H) (e : FaceGlobal.agrees N p Q H) :
    Update N H E p w d m a k g := by
  have same : link Q E=link H E := by
    funext X
    have l : p ≤ num N (union E X) := by
      rw [←s.edge]; exact Mass.mono N (fun _ _ i => .inl i)
    exact propext (and_congr_right' (e _ l))
  obtain ⟨T,l,i⟩ := RowKeys.first s.her s.event
  refine ⟨s.all,s.edge,u _ (s.her _ _ l i.1),?_,FaceGlobal.bound e (by omega) s.limit,
    (change e (by omega) (by omega)).mp s.event,FaceGlobal.noLoss h e s.edge u s.save,
    fun t => s.price (BlockTools.mono (fun _ j => (FaceGlobal.births e s.edge).mpr j) t)⟩
  rw [←same]
  exact FaceLink.width s.all s.her s.width (by omega)

theorem next (s : Site N Q E p w d m a k g) (hw : 2 ≤ w) (high : ∃ i, 2 ≤ k i)
    (bound : ∀ i, k i ≤ B) (j : Fin b) {y : I → SetOf (U ⊕ Fin b) → L × Fin B}
    {t : I → Fin b → Fin B} (big : 2 ≤ b) (surj : ∀ i z, ∃ j, t i j=z) (v : labels g t y) :
    Site (domain N b) (join Q b) (mark E j) (p+1) w d m a k y := by
  refine ⟨grd s.all _,FaceAdjoin.her s.her,by rw [marks,s.edge],
    FaceAdjoin.width s.all s.width hw,?_,?_,keep s.save j big,?_⟩
  · rw [show p+1+m=p+m+1 by omega]; exact FaceAdjoin.cap s.limit
  · rw [show p+1+d=p+d+1 by omega,show p+1+m=p+m+1 by omega]
    exact TagLift.raiseWith s.her s.limit high bound j surj v s.event
  exact fun t => s.price ((FaceAdjoin.count j).mp t)

variable {M : (U : Type) → Family U → Prop}

theorem fromLink (q : FaceGlobal.Closed M) (model : M V P) (gr : Ground D)
    (h : hereditary P) (l : limit D m P) (u : bounded D w P) (hw : 2 ≤ w)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B)
    (t : passes D P d m k f) (dm : d < m) (price : ¬Many (a+1) (maximal P))
    (hp : 1 ≤ p) :
    ∃ (U L : Type) (N : List U) (Q : Family U) (E : SetOf U) (g : I → SetOf U → L),
      Site N Q E p w d m a k g ∧ M U Q ∧ Trace D P f N Q E p g ∧ N.length ≤ D.length+p*B := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases x : p=0
    · subst p
      obtain ⟨A,b,c,r,y,s,v⟩ := TagCut.choose gr h l high bound dm t
      let R := cut P A
      have hr : hereditary R := FaceAnchor.restrict h
      have mR : limit D m R := fun _ a => l _ (h _ _ (fun _ j => .inr j) a)
      obtain ⟨j,z,i,o⟩ := TagCut.initial hr mR r s v
      refine ⟨_,_,domain D b,join R b,mark (nil _) j,z,?_,q.add b (q.star model c),
        grow (start c) j i,by rw [FaceGlobal.length]; omega⟩
      refine ⟨grd gr _,FaceAdjoin.her hr,by rw [marks,FaceBlocks.zero],
        FaceAdjoin.width gr (FaceWidthPort.pinWidth h u) hw,?_,?_,
        keep (FaceAdjoin.start R) j r,?_⟩
      · rw [Nat.add_comm 1 m]; exact FaceAdjoin.cap mR
      · rw [Nat.add_comm 1 d,Nat.add_comm 1 m]; exact o
      intro y
      apply price
      apply BlockTools.mono _ ((FaceAdjoin.count j).mp y)
      intro W j
      exact ((FaceAnchor.maximalIff h).mp j.1).1
    obtain ⟨U,L,N,Q,A,g,s,c,r,e⟩ := ih (by omega)
    have two : 2 ≤ B := by obtain ⟨i,z⟩ := high; exact Nat.le_trans z (bound i)
    let i : Fin B := ⟨0,by omega⟩
    obtain ⟨y,v⟩ := extend g (fun _ x => x) i
    exact ⟨_,_,_,_,_,_,next s hw high bound i two (fun _ j => ⟨j,rfl⟩) v,q.add _ c,grow r i v,
      by rw [FaceGlobal.length,Nat.succ_mul]; omega⟩


theorem uniform (gr : Ground D) (h : hereditary P) (l : limit D m P)
    (u : bounded D w P) (hw : 2 ≤ w) (wp : w ≤ p)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B)
    (t : passes D P d m k f) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U L : Type) (N : List U) (Q : Family U) (E : SetOf U) (g : I → SetOf U → L),
      Update N Q E p w d m a k g ∧ FaceShadow.uniform N p Q ∧ FaceShadow.uniform N p (old Q E) ∧
      Trace D P f N Q E p g ∧ N.length ≤ D.length+p*B := by
  have q : FaceGlobal.Closed (fun _ _ => True) := ⟨fun _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨U,L,N,Q,E,g,s,_,r,e⟩ := fromLink q trivial gr h l u hw high bound t dm price
    (show 1 ≤ p by omega)
  obtain ⟨R,y,b,c⟩ := FaceGlobal.admissible s.all s.her s.width wp
  exact ⟨_,_,_,_,_,_,encode s hw (FaceShadow.her y) b c,y,FaceGlobal.uniformOld y s.edge,
    transfer r c s.edge,e⟩

theorem oriented (gr : Ground D) (model : FaceOriented.Model V P) (l : limit D m P)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B)
    (t : passes D P d m k f) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U L : Type) (N : List U) (G : U → U → Prop) (E : SetOf U) (g : I → SetOf U → L),
      Update N (tour G) E 2 3 d m a k g ∧ (∀ x y, G x y → ¬G y x) ∧
      (∃ x y, G x y ∧ E=FaceSides.pair x y ∧ tour (FaceOriented.erase G x y)=old (tour G) E) ∧
      Trace D P f N (tour G) E 2 g ∧ N.length ≤ D.length+2*B := by
  obtain ⟨h,u⟩ := FaceOriented.width gr model
  obtain ⟨U,L,N,Q,E,g,s,v,r,e⟩ := fromLink FaceOriented.closed model gr h l u
    (by decide) high bound t dm price (by decide : 1 ≤ 2)
  obtain ⟨G,y,b,c⟩ := FaceOriented.isolate s.all v
  have z := encode s (by decide) FaceAnchor.down b c
  exact ⟨_,_,_,_,_,_,z,y,FaceOriented.arc s.all y s.edge z.present,transfer r c s.edge,e⟩

end TagHost
