import Incidence

/- Events may have any number of endpoints. At each endpoint we count
   distinct surviving events related by R, including the receiver. -/
namespace StarWindow
open DeltaFamily Cone
variable {E V : Type} {I : V → E → Prop} {R : E → E → Prop}
  {G H : SetOf E} {b : Nat} {v z : V} {a e : E}

def enough (I : V → E → Prop) (R : E → E → Prop) (k : Nat)
    (S : SetOf E) (v : V) (e : E) :=
  Many k (fun f => S f ∧ I v f ∧ R e f)

def stable (I : V → E → Prop) (R : E → E → Prop) (k : Nat) (G S : SetOf E) :=
  ∀ e, S e → G e ∧ ∀ v, I v e → enough I R k S v e

def live (I : V → E → Prop) (R : E → E → Prop) (k : Nat) (G : SetOf E) (e : E) :=
  ∃ S, stable I R k G S ∧ S e

def star (I : V → E → Prop) (R : E → E → Prop) (k : Nat)
    (G : SetOf E) (v : V) (e : E) :=
  ∃ S : SetOf E, (∀ f, S f → G f ∧ I v f ∧ enough I R k S v f) ∧ S e

theorem closed : stable I R b G (live I R b G) := by
  rintro e ⟨S,h,m⟩
  exact ⟨(h e m).1, fun w t => BlockTools.mono
    (fun _ l => ⟨⟨S,h,l.1⟩,l.2⟩) ((h e m).2 w t)⟩

theorem restrict (l : live I R b G e) (p : I v e) : star I R b G v e := by
  refine ⟨fun f => live I R b G f ∧ I v f,?_,l,p⟩
  rintro f ⟨h,m⟩
  exact ⟨(closed _ h).1,m,BlockTools.mono
    (fun _ t => ⟨⟨t.1,t.2.1⟩,t.2⟩) ((closed _ h).2 v m)⟩

theorem starClosed (s : star I R b G v e) :
    G e ∧ I v e ∧ enough I R b (star I R b G v) v e := by
  obtain ⟨S,h,m⟩ := s
  obtain ⟨g,p,t⟩ := h e m
  exact ⟨g,p,BlockTools.mono (fun _ l => ⟨⟨S,h,l.1⟩,l.2⟩) t⟩

theorem transport {w : V} (s : star I R b G v e)
    (f : E → E) (inj : ∀ i j, f i = f j → i = j)
    (map : ∀ i, G i → I v i → H (f i) ∧ I w (f i))
    (rel : ∀ i j, R i j → R (f i) (f j)) : star I R b H w (f e) := by
  refine ⟨fun j => ∃ i, star I R b G v i ∧ f i = j,?_,e,s,rfl⟩
  rintro _ ⟨i,t,rfl⟩
  obtain ⟨g,p,h⟩ := starClosed t
  exact ⟨(map i g p).1,(map i g p).2,BlockTools.push f inj
    (fun j l => ⟨⟨j,l.1,rfl⟩,(map j (starClosed l.1).1 l.2.1).2,rel _ _ l.2.2⟩) h⟩

-- Each local event can be copied to b distinct stars at any other endpoint.
theorem lift {C : SetOf V} (copies : Many b C)
    (move : ∀ u, C u → ∀ i, star I R b G u i → ∀ w, I w i → u ≠ w →
      ∃ f : V → E, (∀ j k, C j → C k → f j = f k → j = k) ∧
        ∀ j, C j → star I R b G j (f j) ∧ I w (f j) ∧ R i (f j))
    (p : C v) (s : star I R b G v e) : live I R b G e := by
  refine ⟨fun i => ∃ u, C u ∧ star I R b G u i,?_,v,p,s⟩
  rintro i ⟨u,h,t⟩
  refine ⟨(starClosed t).1,fun w l => ?_⟩
  by_cases d : u = w
  · subst w
    exact BlockTools.mono (fun _ r => ⟨⟨u,h,r.1⟩,r.2⟩) (starClosed t).2.2
  obtain ⟨f,m,g⟩ := move u h i t w l d
  obtain ⟨a,k,n⟩ := copies
  exact ⟨fun j => f (a j),fun j => ⟨⟨_,k j,(g _ (k j)).1⟩,(g _ (k j)).2⟩,
    fun j r q => n _ _ (m _ _ (k j) (k r) q)⟩

-- If all old events in A stay fixed, the packet at z prevents any other gain.
theorem detect {P A : SetOf E}
    (old : ∀ i, G i → i ≠ a → H i)
    (frozen : ∀ i, A i → H i → live I R (b+1) G i → live I R (b+1) H i)
    (away : ∀ i, ¬ A i → I z i → ¬ P i)
    (endpoints : ∀ i, ¬ A i → ∀ w, I w i → I w a → w = z)
    (cover : ∀ i, ¬ A i → I z i → R i a → live I R (b+1) G a →
      R i i ∧ Many b (fun j => P j ∧ H j ∧ live I R (b+1) G j ∧ I z j ∧ R i j))
    (h : H e) (p : live I R (b+1) G e) : live I R (b+1) H e := by
  let S := fun i => (H i ∧ live I R (b+1) G i) ∨ live I R (b+1) H i
  refine ⟨S,?_,.inl ⟨h,p⟩⟩
  have keep : ∀ i, live I R (b+1) H i → H i ∧ ∀ w, I w i → enough I R (b+1) S w i :=
    fun i l => ⟨(closed i l).1,fun w q => BlockTools.mono
      (fun _ m => ⟨.inr m.1,m.2⟩) ((closed i l).2 w q)⟩
  rintro i (⟨u,t⟩|l)
  · by_cases m : A i
    · exact keep _ (frozen _ m u t)
    refine ⟨u,fun w q => ?_⟩
    by_cases c : live I R (b+1) G a ∧ I w a ∧ R i a
    · have := endpoints i m w q c.2.1
      subst w
      obtain ⟨r,d⟩ := cover i m q c.2.2 c.1
      have extra := BlockTools.addOne i d (fun l => away i m q l.1)
      apply BlockTools.mono _ extra
      rintro j (rfl|g)
      · exact ⟨.inl ⟨u,t⟩,q,r⟩
      · exact ⟨.inl ⟨g.2.1,g.2.2.1⟩,g.2.2.2⟩
    apply BlockTools.mono _ ((closed _ t).2 w q)
    rintro j l
    have ne : j ≠ a := fun eq => c (eq ▸ l)
    exact ⟨.inl ⟨old _ (closed j l.1).1 ne,l.1⟩,l.2⟩
  exact keep _ l

-- Delete a same-time packet from a local solution and repair every outsider.
theorem patch {P : SetOf E}
    (old : ∀ i, G i → ¬ P i → H i)
    (copies : Many b (fun j => P j ∧ H j ∧ I z j))
    (sym : ∀ i j, R i j → R j i)
    (near : ∀ i j, P i → P j → R i j)
    (repair : ∀ i j, I z i → ¬ P i → P j → R i j →
      R i i ∧ ∀ k, P k → R i k ∧ R k i)
    (out : ¬ P e) (l : star I R (b+1) G z e) : star I R (b+1) H z e := by
  let D := fun i => (star I R (b+1) G z i ∧ ¬ P i) ∨
    (P i ∧ H i ∧ I z i ∧ ∃ j, star I R (b+1) G z j ∧ ¬ P j ∧ R i j)
  refine ⟨D,?_,.inl ⟨l,out⟩⟩
  rintro i (⟨g,n⟩|⟨p,h,u,j,y,m,r⟩)
  · obtain ⟨a,t,s⟩ := starClosed g
    refine ⟨old _ a n,t,?_⟩
    by_cases hit : ∃ j, P j ∧ R i j
    · obtain ⟨j,p,r⟩ := hit
      obtain ⟨re,all⟩ := repair _ _ t n p r
      apply BlockTools.mono _ (BlockTools.addOne i copies (fun q => n q.1))
      rintro _ (rfl|⟨q,h,k⟩)
      · exact ⟨.inl ⟨g,n⟩,t,re⟩
      · exact ⟨.inr ⟨q,h,k,i,g,n,(all _ q).2⟩,k,(all _ q).1⟩
    apply BlockTools.mono _ s
    exact fun j q => ⟨.inl ⟨q.1,fun p => hit ⟨j,p,q.2.2⟩⟩,q.2⟩
  refine ⟨h,u,?_⟩
  apply BlockTools.mono _ (BlockTools.addOne j copies (fun q => m q.1))
  rintro _ (rfl|⟨q,h,k⟩)
  · exact ⟨.inl ⟨y,m⟩,(starClosed y).2.1,r⟩
  have qr := ((repair j i (starClosed y).2.1 m p (sym _ _ r)).2 _ q).2
  exact ⟨.inr ⟨q,h,k,j,y,m,qr⟩,k,near _ _ p q⟩

end StarWindow
