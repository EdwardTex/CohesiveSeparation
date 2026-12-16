import TagCopy

namespace TagSharp
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys FaceAdjoin TagProduct TagTwin
open FaceAnchor (tour)
open TagHost (Trace Update Site)
open Mass (num)
variable {V U I K L : Type} {D : List V} {N : List U} {P : Family V} {Q H : Family U}
  {E : SetOf U} {d m p w a B : Nat} {k : I → Nat}
  {f : I → SetOf V → K} {g : I → SetOf U → L}
  {M : (U : Type) → Family U → Prop}

def almost (N : List U) (Q : Family U) (E : SetOf U) (s : Nat) (g : I → SetOf U → L) :=
  ∃ z, E z ∧ ∀ x, E x → x ≠ z → covered N Q s g x

theorem only (gr : Ground N) (h : hereditary Q) (t : almost N Q E m g)
    (e : gain N Q E d m k g) :
    ∃ z, E z ∧ ¬covered N Q m g z ∧ ∀ x, E x → x ≠ z → covered N Q m g x := by
  obtain ⟨z,v,u⟩ := t
  refine ⟨z,v,fun y => TagTwin.all gr h ?_ e,u⟩
  intro x a
  by_cases r : x=z
  · exact r.symm ▸ y
  exact u x a r

theorem preserve (s : Site N Q E p w d m a k g) (c : almost N Q E (p+m) g)
    (e : FaceGlobal.agrees N p Q H) : almost N H E (p+m) g := by
  obtain ⟨z,v,u⟩ := c
  exact ⟨z,v,fun x y n => TagTwin.transfer s.all e (by omega) (u x y n)⟩

/-- Add a duplicate of each new marked point, keeping the first one
    unprotected. All substitutions are verified on the full rows. -/
theorem fromLink (q : FaceGlobal.Closed M) (model : M V P) (gr : Ground D)
    (h : hereditary P) (l : limit D m P) (u : bounded D w P) (hw : 2 ≤ w)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B)
    (t : passes D P d m k f) (dm : d < m) (price : ¬Many (a+1) (maximal P))
    (hp : 1 ≤ p) :
    ∃ (U L : Type) (N : List U) (Q : Family U) (E : SetOf U) (g : I → SetOf U → L),
      Site N Q E p w d m a k g ∧ M U Q ∧ Trace D P f N Q E p g ∧
      almost N Q E (p+m) g ∧ N.length ≤ D.length+p*B+(p-1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases x : p=0
    · subst p
      obtain ⟨U,L,N,Q,E,g,s,c,r,e⟩ := TagHost.fromLink q model gr h l u hw high bound
        t dm price (by decide : 1 ≤ 1)
      refine ⟨_,_,_,_,_,_,s,c,r,?_,by omega⟩
      obtain ⟨z,y,_⟩ := gap (D:=N) (A:=FaceBlocks.nil U) (B:=E)
        (by rw [FaceBlocks.zero,s.edge]; decide)
      refine ⟨z,y,?_⟩
      intro v j n
      have a : sub (FaceSides.pair v z) E := fun _ a => (FaceSides.inside.mp a).elim
        (fun b => b.symm ▸ j) (fun b => b.symm ▸ y)
      have b := Mass.mono N (fun z _ => a z)
      rw [FaceSides.twins s.all n,s.edge] at b
      omega
    obtain ⟨U,L,N,Q,A,g,s,c,r,⟨z,j,b⟩,e⟩ := ih (by omega)
    have two : 2 ≤ B := by obtain ⟨i,y⟩ := high; exact Nat.le_trans y (bound i)
    let v : Fin B := ⟨0,by omega⟩
    let i := Fin.last B
    obtain ⟨y,a⟩ := extend g (fun _ => TagCopy.spare v) i
    refine ⟨_,_,_,_,_,_,TagHost.next s hw high bound i (by omega)
      (fun _ z => ⟨z.castSucc,TagCopy.spareCast _ _⟩) a,
      q.add _ c,TagHost.grow r i a,?_,by rw [FaceGlobal.length,Nat.succ_mul]; omega⟩
    rw [show p+1+m=p+m+1 by omega]
    refine ⟨.inl z,j,?_⟩
    rintro (x|x) l n
    · exact TagCopy.earlier s.limit a (b x l (fun e => n (congrArg Sum.inl e)))
    have r : x=i := l
    subst x
    exact TagCopy.protect s.limit v a

theorem uniform (gr : Ground D) (h : hereditary P) (l : limit D m P)
    (u : bounded D w P) (hw : 2 ≤ w) (wp : w ≤ p)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B)
    (t : passes D P d m k f) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U L : Type) (N : List U) (Q : Family U) (E : SetOf U) (g : I → SetOf U → L),
      Update N Q E p w d m a k g ∧ FaceShadow.uniform N p Q ∧ FaceShadow.uniform N p (old Q E) ∧
      Trace D P f N Q E p g ∧ almost N Q E (p+m) g ∧ N.length ≤ D.length+p*B+(p-1) := by
  have q : FaceGlobal.Closed (fun _ _ => True) := ⟨fun _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨U,L,N,Q,E,g,s,_,r,z,e⟩ := fromLink q trivial gr h l u hw high bound t dm price
    (show 1 ≤ p by omega)
  obtain ⟨R,y,b,c⟩ := FaceGlobal.admissible s.all s.her s.width wp
  exact ⟨_,_,_,_,_,_,TagHost.encode s hw (FaceShadow.her y) b c,y,FaceGlobal.uniformOld y s.edge,
    TagHost.transfer r c s.edge,preserve s z c,e⟩

theorem oriented (gr : Ground D) (model : FaceOriented.Model V P) (l : limit D m P)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B)
    (t : passes D P d m k f) (dm : d < m) (price : ¬Many (a+1) (maximal P)) :
    ∃ (U L : Type) (N : List U) (G : U → U → Prop) (E : SetOf U) (g : I → SetOf U → L),
      Update N (tour G) E 2 3 d m a k g ∧ (∀ x y, G x y → ¬G y x) ∧
      (∃ x y, G x y ∧ E=FaceSides.pair x y ∧ tour (FaceOriented.erase G x y)=old (tour G) E) ∧
      Trace D P f N (tour G) E 2 g ∧ almost N (tour G) E (2+m) g ∧ N.length ≤ D.length+2*B+1 := by
  obtain ⟨h,u⟩ := FaceOriented.width gr model
  obtain ⟨U,L,N,Q,E,g,s,v,r,z,e⟩ := fromLink FaceOriented.closed model gr h l u
    (by decide) high bound t dm price (by decide : 1 ≤ 2)
  obtain ⟨G,y,b,c⟩ := FaceOriented.isolate s.all v
  have a := TagHost.encode s (by decide) FaceAnchor.down b c
  exact ⟨_,_,_,_,_,_,a,y,FaceOriented.arc s.all y s.edge a.present,
    TagHost.transfer r c s.edge,preserve s z c,e⟩


/-- Forcing replacements on p-1 points costs no extra maximal births
    compared with the scalar optimum. -/
theorem uniformBudget (hw : 2 ≤ w) (wp : w ≤ p) (dm : d < m) (hb : 2 ≤ B)
    (bound : ∀ i, k i ≤ B) (hit : ∃ i, k i=B) :
    FaceGlobal.Actual p w d m B a ↔
    ∃ (U L : Type) (N : List U) (Q : Family U) (E : SetOf U) (g : I → SetOf U → L),
      Update N Q E p w d m a k g ∧ FaceShadow.uniform N p Q ∧ FaceShadow.uniform N p (old Q E) ∧
      almost N Q E (p+m) g := by
  constructor
  · intro y
    obtain ⟨V,D,P,r,h,u,l,c,z⟩ := FaceBudget.necessary (FaceBudget.forget y)
    obtain ⟨j,e⟩ := hit
    obtain ⟨U,L,N,Q,F,g,s,t,b,_,v,_⟩ := uniform r h l u hw wp ⟨j,by omega⟩ bound
      (TagBudget.distinct h bound c) dm z
    exact ⟨_,_,_,_,_,_,s,t,b,v⟩
  rintro ⟨U,L,N,Q,F,g,s,t,b,_⟩
  exact (TagBudget.uniform hw wp dm hb bound hit).mp ⟨_,_,_,_,_,_,s,t,b⟩

theorem orientedBudget (dm : d < m) (hb : 2 ≤ B) (bound : ∀ i, k i ≤ B) (hit : ∃ i, k i=B) :
    FaceOriented.Actual d m B a ↔
    ∃ (U L : Type) (N : List U) (G : U → U → Prop) (E : SetOf U) (g : I → SetOf U → L),
      Update N (tour G) E 2 3 d m a k g ∧ (∀ x y, G x y → ¬G y x) ∧
      (∃ x y, G x y ∧ E=FaceSides.pair x y ∧ tour (FaceOriented.erase G x y)=old (tour G) E) ∧
      almost N (tour G) E (2+m) g := by
  constructor
  · intro y
    obtain ⟨V,D,P,r,u,l,c,z⟩ := (FaceOriented.equivalence hb dm).mpr y
    obtain ⟨j,e⟩ := hit
    obtain ⟨U,L,N,G,F,g,s,t,b,_,v,_⟩ := oriented r u l ⟨j,by omega⟩ bound
      (TagBudget.distinct (FaceOriented.width r u).1 bound c) dm z
    exact ⟨_,_,_,_,_,_,s,t,b,v⟩
  rintro ⟨U,L,N,G,F,g,s,t,b,_⟩
  exact (TagBudget.oriented dm hb bound hit).mp ⟨_,_,_,_,_,_,s,t,b⟩

end TagSharp
