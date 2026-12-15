import FaceColumns

namespace FaceEighteen
open DeltaFamily Cone FaceMix FaceColumns FaceCount
open FaceCube (used tops)
variable {V : Type} {C P : Family V} {a b c x y z : V} {D : List V}
  {X I W U : SetOf V} {m : Nat}

def patterns (C : Family V) (I : SetOf V) (m : Nat) (R : Family V) :=
  Many m R ∧ (∀ T, R T → C T) ∧ (∀ A B, R A → R B → agree I A B → A = B)

theorem single (I : SetOf V) (w : C W) :
    patterns C I 1 (fun T => T = W) :=
  ⟨⟨fun _ => W,fun _ => rfl,fun _ _ _ => by omega⟩,
    fun _ t => t.symm ▸ w,fun _ _ l j _ => l.trans j.symm⟩

theorem insert {R : Family V} (h : patterns C I m R) (w : C W)
    (f : ∀ T, R T → ¬agree I W T) :
    patterns C I (m+1) (fun T => T=W ∨ R T) := by
  refine ⟨BlockTools.addOne W h.1 (fun p => f W p (self _ _)),
    fun _ t => t.elim (fun e => e.symm ▸ w) (h.2.1 _),?_⟩
  rintro A B (rfl|p) (rfl|q) e
  · rfl
  · exact (f _ q e).elim
  · exact (f _ p (fun _ g => (e _ g).symm)).elim
  exact h.2.2 _ _ p q e

theorem pick (r : Rules C) (x y : V) (i : used C x) (j : used C y) :
    ∃ T, C T ∧ T x ∧ T y := by
  obtain ⟨f,p,_⟩ := r.two x y i j
  exact ⟨_,p 0⟩

theorem triangle (r : Rules C) (q : triple C a b c) :
    ∃ R, patterns C (near C a) 3 R := by
  obtain ⟨A,f,i,j⟩ := pick r _ _ q.1 q.2.1
  obtain ⟨B,g,l,k⟩ := pick r _ _ q.1 q.2.2.1
  obtain ⟨T,h,u,v⟩ := pick r _ _ q.2.1 q.2.2.1
  have two := insert (single (near C a) f) g (by
    rintro _ rfl e
    exact ban q f i j ((e c (.inr ⟨_,flip q⟩)).mp k))
  refine ⟨_,insert two h ?_⟩
  rintro _ (rfl|rfl) e
  · exact ban q h ((e _ (center _ _)).mpr l) u v
  exact ban q h ((e _ (center _ _)).mpr i) u v

theorem four (p : fork C a) : ∃ R, patterns C (near C a) 4 R := by
  obtain ⟨b,c,u,v,q,g,⟨A,t,i,j,k⟩,⟨B,h,l,m,n⟩,⟨F,d,r,s,w⟩,G,f,o,x,z⟩ := p
  have y : near C a c := .inr ⟨_,flip q⟩
  have e : near C a v := .inr ⟨_,flip g⟩
  have two := insert (single (near C a) t) h (by
    rintro _ rfl eq
    exact ban g t i k ((eq _ e).mp n))
  have three := insert two d (by
    rintro _ (rfl|rfl) eq
    · exact ban q h l m ((eq _ y).mp s)
    exact ban q t i j ((eq _ y).mp s))
  refine ⟨_,insert three f ?_⟩
  rintro _ (rfl|rfl|rfl) eq
  · exact ban g d r w ((eq _ e).mp z)
  · exact ban q h l m ((eq _ y).mp x)
  exact ban q t i j ((eq _ y).mp x)

theorem heavy (d : Ground D) (her : hereditary P) (h : ternary P)
    (ok : ∀ T, C T → maximal P T ∧ sub X T) (r : Rules C) (p : fork C a) :
    Many 20 (tops P X) := by
  obtain ⟨R,m,j,e⟩ := four p
  have g (x y) (q : triple C a x y) := leaf r p q
  obtain ⟨b,c,_,_,q,_⟩ := p
  obtain ⟨T,w,u,v⟩ := pick r _ _ q.2.1 q.2.2.1
  apply finish (U:=T) (n:=5) d h her ok (closed r g) m j e (by decide)
  exact BlockTools.mono (fun _ t => ⟨fromRow ok t.1,
    constant r g w t.1 (fun i => ban q w i u v)
      (fun i => ban q t.1 i t.2.1 t.2.2)⟩) (r.two _ _ q.2.1 q.2.2.1)

theorem differ (r : Rules C) (w : C W) (t : C U) (ne : W ≠ U) :
    ∃ a b c, triple C a b c ∧ ¬(W a ↔ U a) := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply antisym
  · intro a p
    apply Classical.byContradiction
    intro m
    obtain ⟨b,c,_,_,g⟩ := r.block _ t a ⟨W,w,p⟩ m
    exact no ⟨_,_,_,g,fun k => m (k.mp p)⟩
  intro a p
  apply Classical.byContradiction
  intro m
  obtain ⟨b,c,_,_,g⟩ := r.block _ w a ⟨U,t,p⟩ m
  exact no ⟨_,_,_,g,fun k => m (k.mpr p)⟩

/-- Two of five rows omit the same point of a given conflict. -/
theorem pigeon {R : Family V} (q : triple C a b c) (subR : ∀ T, R T → C T)
    (m : Many 5 R) :
    ∃ W U, R W ∧ R U ∧ W ≠ U ∧
      ((¬W a ∧ ¬U a) ∨ (¬W b ∧ ¬U b) ∨ (¬W c ∧ ¬U c)) := by
  apply Classical.byContradiction
  intro no
  have t : Many 5 (fun x => x=a ∨ x=b ∨ x=c) := by
    apply mapMany (fun T x => R T ∧ (x=a ∨ x=b ∨ x=c) ∧ ¬T x) _ _ m
    · intro T u
      by_cases i : T a
      · by_cases j : T b
        · exact ⟨c,.inr (.inr rfl),u,.inr (.inr rfl),ban q (subR _ u) i j⟩
        exact ⟨b,.inr (.inl rfl),u,.inr (.inl rfl),j⟩
      exact ⟨a,.inl rfl,u,.inl rfl,i⟩
    rintro W U x ⟨w,l,i⟩ ⟨u,_,j⟩
    apply Classical.byContradiction
    intro e
    apply no ⟨_,_,w,u,e,?_⟩
    rcases l with rfl|rfl|rfl
    · exact .inl ⟨i,j⟩
    · exact .inr (.inl ⟨i,j⟩)
    exact .inr (.inr ⟨i,j⟩)
  have y := BlockTools.bound (xs:=[a,b,c]) t (fun _ v => by simpa using v)
  exact (by decide : ¬5 ≤ [0,1,2].length) y

theorem twice (r : Rules C) (n : ∀ v, ¬fork C v) (q : triple C a b c)
    (w : C W) (u : C U) (i : (¬W a ∧ ¬U a) ∨ (¬W b ∧ ¬U b) ∨ (¬W c ∧ ¬U c)) :
    agree (near C a) W U := by
  rcases i with i|i|i
  · exact constant r (fun _ _ _ => n _) w u i.1 i.2
  · have g := constant r (a:=b) (fun _ _ _ => n _) w u i.1 i.2
    exact fun _ j => g _ (trans r n (.inr ⟨_,swap q⟩) j)
  have g := constant r (a:=c) (fun _ _ _ => n _) w u i.1 i.2
  exact fun _ j => g _ (trans r n (.inr ⟨_,swap (flip q)⟩) j)

theorem light (d : Ground D) (her : hereditary P) (h : ternary P)
    (ok : ∀ T, C T → maximal P T ∧ sub X T) (r : Rules C) (n : ∀ v, ¬fork C v)
    (q : triple C a b c) : Many 18 (tops P X) := by
  have f := r.two _ _ q.2.1 q.2.2.1
  have common {T Z : SetOf V} (s : pair C b c T) (t : pair C b c Z) :
      agree (near C a) T Z :=
    constant r (fun _ _ _ => n _) s.1 t.1 (fun j => ban q s.1 j s.2.1 s.2.2)
      (fun j => ban q t.1 j t.2.1 t.2.2)
  obtain ⟨L,M,l,m,ne⟩ := HubTruss.pair (BlockTools.weaken (by decide : 2 ≤ 5) f)
  obtain ⟨u,v,w,g,e⟩ := differ r l.1 m.1 ne
  have dis (x) (i : near C a x) (j : near C u x) : False :=
    e (common l m _ (trans r n i (symmetry j)))
  obtain ⟨T,Z,s,t,bad,k⟩ := pigeon g (fun _ p => p.1) f
  have eq := twice r n g s.1 t.1 k
  let B := fun Y => fixed C P X Y ∧ agree (near C u) T Y ∧ agree (near C a) T Y
  have two : Many 2 B := by
    have one : Many 1 (fun Y => Y=Z) := ⟨fun _ => Z,fun _ => rfl,fun _ _ _ => by omega⟩
    apply BlockTools.mono _ (BlockTools.addOne T one bad)
    rintro Y (rfl|rfl)
    · exact ⟨fromRow ok s.1,self _ _,self _ _⟩
    exact ⟨fromRow ok t.1,eq,common s t⟩
  obtain ⟨R,i,j,p⟩ := triangle r g
  obtain ⟨S,y,z,o⟩ := triangle r q
  have six := expand (U:=T) (W:=T) h her ok (closed r (a:=u) (fun _ _ _ => n _))
    dis i j p (by decide : 0 < 2) two
  exact finish d h her ok (closed r (a:=a) (fun _ _ _ => n _)) y z o (by decide : 0 < 3*2) six

theorem bound (d : Ground D) (her : hereditary P) (h : ternary P)
    (ok : ∀ T, C T → maximal P T ∧ sub X T) (r : Rules C) (m : Many 2 C) :
    Many 18 (tops P X) := by
  by_cases p : ∃ a, fork C a
  · obtain ⟨a,f⟩ := p
    exact BlockTools.weaken (by decide : 18 ≤ 20) (heavy d her h ok r f)
  obtain ⟨A,B,t,u,j⟩ := HubTruss.pair m
  obtain ⟨a,b,c,q,_⟩ := differ r t u j
  exact light d her h ok r (fun _ g => p ⟨_,g⟩) q

end FaceEighteen
