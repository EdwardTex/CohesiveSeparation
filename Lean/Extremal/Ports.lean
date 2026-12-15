import TwinCount
open Pivot FivePoint MoonBound Mass RigidMIS FrozenBound PathBound Heavy Cubic TwinCount
open scoped Classical
namespace Ports
variable {V : Type} {A B : Graph V} {D : List V} {L : Family V} {x y z w u v : V}

theorem flip (b : Simple B) (p : Twin D B x y z w u v) : Twin D B y x u v z w := by
  have s := p.sub; have d := p.nd; simp [List.cons_subset] at s; simp at d
  exact ⟨by simp [List.cons_subset]; grind,by simp; grind,b.sym _ _ p.xy,p.yu,p.yv,p.uv,p.xz,p.xw,p.zw,p.ry,p.rx⟩

theorem exFlip (D : List V) (B : Graph V) (x y z w u v i : V) :
    Ext D B [y,x,u,v,z,w] i ↔ Ext D B [x,y,z,w,u,v] i := by
  simp [Ext,and_comm,and_left_comm,and_assoc]

def Cross (B : Graph V) (z w u v : V) := B z u ∨ B z v ∨ B w u ∨ B w v
theorem symCross (b : Simple B) : Cross B z w u v ↔ Cross B u v z w := by
  have e (i j : V) : B i j ↔ B j i := ⟨b.sym _ _,b.sym _ _⟩
  unfold Cross; rw [e z u,e z v,e w u,e w v]; grind

theorem forced (b : Simple B) (f : IsFam B D L) (low : HeavyAt D B)
    (p : Twin D B x y z w u v) {S : V → Prop} (m : S ∈ L) (q : Only y z w S) :
    ∃ k ∈ D, k ∉ [x,y,z,w,u,v] ∧ B z k ∧ S k ∧ Row D B z [z,x,w,k] := by
  have d := p.nd; simp at d
  have s := p.sub; simp [List.cons_subset] at s
  have ny : ¬B z y := by
    intro e; have := (p.ry z (by grind)).mp (.inr (b.sym _ _ e)); simp at this; grind
  have nx := fun t => (f.2 _ m).2.1 _ _ t q.1 p.xy
  have nu := fun t => (f.2 _ m).2.1 _ _ q.1 t p.yu
  have nv := fun t => (f.2 _ m).2.1 _ _ q.1 t p.yv
  obtain ⟨k,t,e⟩ := ((f.2 _ m).2.2 z (by grind)).resolve_left q.2.1
  have mk := (f.2 _ m).1 _ t
  have l : k ∉ [x,y,z,w,u,v] := by simp; unfold Only at q; grind
  exact ⟨k,mk,l,e,t,row4 low (by grind) (by grind) (by grind) mk
    (by simp at l ⊢; grind) (b.sym _ _ p.xz) p.zw e⟩

theorem changeOrder (b : Simple B) (p : Twin D B x y z w u v) : Twin D B x y w z u v := by
  have s := p.sub; have d := p.nd; simp [List.cons_subset] at s; simp at d
  refine ⟨by simp [List.cons_subset]; grind,by simp; grind,p.xy,p.xw,p.xz,b.sym _ _ p.zw,p.yu,p.yv,p.uv,?_,p.ry⟩
  intro i m; rw [p.rx i m]; simp [or_comm]

theorem missing (b : Simple B) (f : IsFam B D L) (low : HeavyAt D B)
    (p : Twin D B x y z w u v) :
    only L y z w ≤ g (D.length-7) ∧
    (only L y z w ≠ 0 → Ext D B [x,y,z,w,u,v] z ∧ Ext D B [x,y,z,w,u,v] w ∧ ¬Cross B z w u v) := by
  by_cases zero : only L y z w = 0
  · simp [zero]
  obtain ⟨S,m⟩ := List.exists_mem_of_ne_nil (inside L (Only y z w))
    (by intro e; apply zero; unfold only num; rw [e]; rfl)
  obtain ⟨sm,q⟩ := mem.mp m
  obtain ⟨k,mk,l,e,_,r⟩ := forced b f low p sm q
  obtain ⟨o,mo,l',e',_,r'⟩ := forced b f low (changeOrder b p) sm ⟨q.1,q.2.2,q.2.1⟩
  have sub := p.sub; have d := p.nd
  constructor
  · have c (T) (t : T ∈ L) (a : Only y z w T) :
        T k ∧ ¬T x ∧ ¬T u ∧ ¬T v := by
      obtain ⟨i,mi,h,g,j,_⟩ := forced b f low p t a
      have := (r i mi).mp (.inr g)
      have eq : i=k := by simp at this h; grind
      exact ⟨eq ▸ j,fun j => (f.2 T t).2.1 _ _ j a.1 p.xy,
        fun j => (f.2 T t).2.1 _ _ a.1 j p.yu,fun j => (f.2 T t).2.1 _ _ a.1 j p.yv⟩
    apply fixedList b f (Only y z w) (k::[x,y,z,w,u,v])
      (List.nodup_cons.mpr ⟨l,d⟩) (List.cons_subset.mpr ⟨mk,sub⟩)
    intro T t a U u g
    have i := c T t a; have j := c U u g; unfold Only at a g; simp; grind
  intro _
  refine ⟨⟨k,mk,l,e⟩,⟨o,mo,by simp at l' ⊢; grind,e'⟩,?_⟩
  simp [List.cons_subset] at sub
  have i := r u (by grind); have j := r v (by grind)
  have a := r' u (by grind); have c := r' v (by grind)
  simp [Near] at i j a c; simp at d l l'; unfold Cross; grind

theorem shut (a : Simple A) (f : IsFam A D L) (low : HeavyAt D A)
    (p : Twin D A x y z w u v) (r : Row D A z [z,x,w]) : only L y z w = 0 := by
  apply Classical.byContradiction; intro no
  obtain ⟨⟨k,m,l,e⟩,_⟩ := (missing a f low p).2 no
  have := (r k m).mp (.inr e); simp at this l; grind

theorem cn4 (low : HeavyAt D B) (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (d : [x,y,z,w].Nodup) (i : B x y) (j : B x z) (k : B x w) : cn D B x = 4 :=
  Nat.le_antisymm (low _ mx) (cardList (W:=[x,y,z,w]) d
    (by simp [List.cons_subset,mx,my,mz,mw]) (by simp [Near,i,j,k]))

theorem exposed (b : Simple B) (nd : D.Nodup) (cl : Cluster D A B)
    (p : Twin D B x y z w u v) (h : ¬Central D B y) (c : ¬Cross B z w u v) :
    Ext D B [x,y,z,w,u,v] z ∨ Ext D B [x,y,z,w,u,v] w := by
  have s := p.sub; simp [List.cons_subset] at s
  have d := p.nd; simp at d
  have cx := cn4 cl.1 (by grind) (by grind) (by grind) (by grind) (by simp; grind) p.xy p.xz p.xw
  apply Classical.byContradiction; intro t
  have r (i j : V) (a : B x i) (g : B i j) (l : i=z ∧ j=w ∨ i=w ∧ j=z) :
      Row D B i [i,x,j] := by
    intro k m; constructor
    · intro e
      rcases e with rfl|e
      · simp
      have ny : k ≠ y := by
        rintro rfl
        have := (p.ry i (by grind)).mp (.inr (b.sym _ _ e)); simp at this; grind
      have fin : k ∈ [x,y,z,w,u,v] := by
        apply Classical.byContradiction; intro no; apply t
        rcases l with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact .inl ⟨k,m,no,e⟩
        exact .inr ⟨k,m,no,e⟩
      simp at fin ⊢; unfold Cross at c; grind
    intro m; simp at m; rcases m with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (b.sym _ _ a)
    exact .inr g
  have rz := r _ _ p.xz p.zw (.inl ⟨rfl,rfl⟩)
  have rw' := r _ _ p.xw (b.sym _ _ p.zw) (.inr ⟨rfl,rfl⟩)
  have cz := smallRow nd rz; have cw := smallRow nd rw'
  apply h; intro i mi ci
  obtain ⟨j,mj,l,o⟩ := cl.2.2 _ (by grind) _ mi cx ci
  have q := (p.rx _ mj).mp l; simp at q
  have k := ns b o
  have iz : i ≠ z := by rintro rfl; omega
  have iw : i ≠ w := by rintro rfl; omega
  have yx := b.sym _ _ p.xy
  rcases q with rfl|rfl|rfl|rfl
  · have := (p.rx _ mi).mp k; simp at this; unfold Near; grind
  · exact k
  · have := (rz _ mi).mp k; simp at this; unfold Near; grind
  · have := (rw' _ mi).mp k; simp at this; unfold Near; grind

theorem notFour (b : Simple B) (cl : Cluster D A B) (p : Twin D B x y z w u v)
    (hz : Ext D B [x,y,z,w,u,v] z) (hw : Ext D B [x,y,z,w,u,v] w)
    (hu : Ext D B [x,y,z,w,u,v] u) (hv : Ext D B [x,y,z,w,u,v] v) : False := by
  obtain ⟨i,mi,li,zi⟩ := hz
  obtain ⟨j,mj,lj,wj⟩ := hw
  obtain ⟨k,mk,lk,uk⟩ := hu
  obtain ⟨l,ml,ll,vl⟩ := hv
  have s := p.sub; simp [List.cons_subset] at s
  have d := p.nd; simp at d li lj lk ll
  have m (a c e r : V) (t : [a,c,e,r].Nodup) (ma : a ∈ D) (mc : c ∈ D)
      (me : e ∈ D) (mr : r ∈ D) (g : B a c) (h : B a e) (p : B a r) :
      cn D B a = 4 ∧ Row D B a [a,c,e,r] :=
    ⟨cn4 cl.1 ma mc me mr t g h p,row4 cl.1 ma mc me mr t g h p⟩
  obtain ⟨cz,rz⟩ := m z x w i (by simp; grind) (by grind) (by grind) (by grind) mi (b.sym _ _ p.xz) p.zw zi
  obtain ⟨cw,rw'⟩ := m w x z j (by simp; grind) (by grind) (by grind) (by grind) mj (b.sym _ _ p.xw) (b.sym _ _ p.zw) wj
  obtain ⟨cu,ru⟩ := m u y v k (by simp; grind) (by grind) (by grind) (by grind) mk (b.sym _ _ p.yu) p.uv uk
  obtain ⟨cv,rv⟩ := m v y u l (by simp; grind) (by grind) (by grind) (by grind) ml (b.sym _ _ p.yv) (b.sym _ _ p.uv) vl
  have ik : i=k := by
    obtain ⟨o,t,q,h⟩ := cl.2.2 _ (by grind) _ (by grind) cz cu
    have a := (rz _ t).mp q; have b := (ru _ t).mp h; simp at a b; grind
  have jk : j=k := by
    obtain ⟨o,t,q,h⟩ := cl.2.2 _ (by grind) _ (by grind) cw cu
    have a := (rw' _ t).mp q; have b := (ru _ t).mp h; simp at a b; grind
  have il : i=l := by
    obtain ⟨o,t,q,h⟩ := cl.2.2 _ (by grind) _ (by grind) cz cv
    have a := (rz _ t).mp q; have b := (rv _ t).mp h; simp at a b; grind
  subst j; subst l; subst k
  have t : 5 ≤ cn D B i := cardList (W:=[i,z,w,u,v]) (by simp; grind)
    (by simp [List.cons_subset]; grind) (by simp [Near,b.sym _ _ zi,b.sym _ _ wj,b.sym _ _ uk,b.sym _ _ vl])
  have := cl.1 i mi; omega
