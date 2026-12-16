import TagHost

namespace TagBudget
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys TagHost
open FaceAnchor (tour cut)
open Mass (num)
variable {V I K : Type} {D : List V} {P : Family V} {E : SetOf V}
  {d m p w a B : Nat} {k : I → Nat} {f : I → SetOf V → K}

/-- One maximum demand gives a lower bound even with arbitrary collisions. -/
theorem lower (hit : ∃ i, k i=B) (t : passes D P d m k f) :
    cert D d m B P := by
  obtain ⟨i,l⟩ := hit
  obtain ⟨W,u⟩ := t
  refine ⟨_,⟨_,u⟩,(stable D P d m k f).top,?_⟩
  intro T s X j n
  rw [←l]
  apply mapMany (fun z Y => f i Y=z) _ (fun _ _ _ b e => b.symm.trans e) (extensions (s.2.2 X n j) i)
  rintro z ⟨Y,t,v,e⟩
  exact ⟨_,⟨t,v⟩,e⟩

theorem distinct (h : hereditary P) (bound : ∀ i, k i ≤ B) (t : cert D d m B P) :
    passes D P d m k (fun _ W => W) := by
  obtain ⟨C,⟨W,w⟩,u,v⟩ := t
  refine ⟨_,greatest h (C:=C) ⟨u,?_⟩ _ w⟩
  rintro X n ⟨T,t,j⟩ i
  exact BlockTools.mono (fun Y y => ⟨Y,y.1,y.2,rfl⟩)
    (BlockTools.weaken (bound i) (v _ t _ j n))

theorem localTest (h : hereditary P) (v : num D E=p)
    (t : gain D P E (p+d) (p+m) k f) (hit : ∃ i, k i=B) :
    cert D d m B (link P E) := by
  rw [←v] at t
  exact lower hit (extract h t)

def Uniform (p w d m a : Nat) (k : I → Nat) :=
  ∃ (V K : Type) (D : List V) (P : Family V) (E : SetOf V) (f : I → SetOf V → K),
    Update D P E p w d m a k f ∧ FaceShadow.uniform D p P ∧ FaceShadow.uniform D p (old P E)

def Oriented (d m a : Nat) (k : I → Nat) :=
  ∃ (V K : Type) (D : List V) (G : V → V → Prop) (E : SetOf V) (f : I → SetOf V → K),
    Update D (tour G) E 2 3 d m a k f ∧ (∀ x y, G x y → ¬G y x) ∧
    ∃ x y, G x y ∧ E=FaceSides.pair x y ∧ tour (FaceOriented.erase G x y)=old (tour G) E

theorem uniformLower (gr : Ground D) (v : num D E=p) (h : FaceShadow.uniform D p P)
    (u : bounded D w (link P E)) (l : limit D m (link P E))
    (t : gain D P E (p+d) (p+m) k f) (hit : ∃ i, k i=B)
    (price : ¬Many (a+1) (birth P E)) : FaceBudget.Local w d m B a :=
  ⟨_,D,link P E,gr,FaceLink.down (FaceShadow.her h),u,l,
    localTest (FaceShadow.her h) v t hit,by rw [←FaceLink.count]; exact price⟩

theorem orientedLower {G : V → V → Prop} (gr : Ground D) (v : num D E=2)
    (h : ∀ x y, G x y → ¬G y x) (l : limit D m (link (tour G) E))
    (t : gain D (tour G) E (2+d) (2+m) k f) (hit : ∃ i, k i=B)
    (price : ¬Many (a+1) (birth (tour G) E)) : FaceOriented.Local d m B a := by
  obtain ⟨W,i,j⟩ := RowKeys.first FaceAnchor.down t
  obtain ⟨H,U,b,c⟩ := FaceOriented.pin (FaceOriented.base h) (FaceAnchor.down _ _ i j.1)
  refine ⟨_,D,link (tour G) E,gr,⟨H,fun x => ¬ E x ∧ U x,b,?_⟩,l,
    localTest FaceAnchor.down v t hit,by rw [←FaceLink.count]; exact price⟩
  intro X
  change away E X ∧ cut (tour G) E X ↔ _
  rw [c]
  exact ⟨fun ⟨n,u,p⟩ => ⟨fun x i => ⟨n x i,u x i⟩,p⟩,
    fun ⟨z,p⟩ => ⟨fun x i => (z x i).1,fun x i => (z x i).2,p⟩⟩

theorem uniform (hw : 2 ≤ w) (wp : w ≤ p) (dm : d < m) (hb : 2 ≤ B)
    (bound : ∀ i, k i ≤ B) (hit : ∃ i, k i=B) :
    Uniform p w d m a k ↔ FaceGlobal.Actual p w d m B a := by
  constructor
  · rintro ⟨V,K,D,P,E,f,s,y,_⟩
    exact FaceBudget.sufficient hw wp hb dm (uniformLower s.all s.edge y s.width
      (linkLimit (by rw [s.edge]; exact s.limit)) s.event hit s.price)
  intro z
  obtain ⟨V,D,P,r,h,u,l,c,y⟩ := FaceBudget.necessary (FaceBudget.forget z)
  obtain ⟨j,e⟩ := hit
  obtain ⟨U,L,N,Q,F,g,s,t,b,_,_⟩ := TagHost.uniform r h l u hw wp ⟨j,by omega⟩ bound
    (distinct h bound c) dm y
  exact ⟨_,_,_,_,_,_,s,t,b⟩

theorem oriented (dm : d < m) (hb : 2 ≤ B) (bound : ∀ i, k i ≤ B) (hit : ∃ i, k i=B) :
    Oriented d m a k ↔ FaceOriented.Actual d m B a := by
  rw [←FaceOriented.equivalence hb dm]
  constructor
  · rintro ⟨V,K,D,G,E,f,s,y,_⟩
    exact orientedLower s.all s.edge y (linkLimit (by rw [s.edge]; exact s.limit))
      s.event hit s.price
  rintro ⟨V,D,P,r,u,l,c,y⟩
  obtain ⟨j,e⟩ := hit
  obtain ⟨U,L,N,G,F,g,s,t,b,_,_⟩ := TagHost.oriented r u l ⟨j,by omega⟩ bound
    (distinct (FaceOriented.width r u).1 bound c) dm y
  exact ⟨_,_,_,_,_,_,s,t,b⟩

theorem sandwich (wp : 2 ≤ p) (wb : 3 ≤ w) (dm : d < m) (hb : 2 ≤ B)
    (bound : ∀ i, k i ≤ B) (hit : ∃ i, k i=B) :
    (Uniform p 2 d m a k → Oriented d m a k) ∧
    (Oriented d m a k → Uniform w 3 d m a k) := by
  rw [uniform (by decide) wp dm hb bound hit,oriented dm hb bound hit,
    uniform (by decide) wb dm hb bound hit]
  exact FaceBudget.sandwich hb dm wp wb

end TagBudget
