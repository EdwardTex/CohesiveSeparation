import BiEndpoint

namespace TwinWing
open ButterflyBlock BiLoss BiBoundary Cone BlockTools
variable {R C : Type} {G H : Mat R C} {x i : R} {y j : C} {k : Nat}

def around (G : Mat R C) (x : R) (y : C) (i : R) (j : C) :=
  ∃ a b, fly G x y (a,b) ∧ (i = x ∨ i = a) ∧ (j = y ∨ j = b)

def twins (G : Mat R C) (x : R) (k : Nat) :=
  Many k (fun a => a ≠ x ∧ G a = G x)

theorem separate (d : ∀ a b, H a b → add G x y a b) (p : G i j)
    (no : ¬around (add G x y) x y i j) {z : R × C} (f : fly H i j z) :
    G i z.2 ∧ G z.1 j ∧ G z.1 z.2 := by
  obtain ⟨a,b,u,v,w⟩ := f
  have q := d _ _ u
  have r := d _ _ v
  have s := d _ _ w
  have h : add G x y i j := .inl p
  have test : ∀ t c, fly (add G x y) x y (t,c) →
      (i=x ∨ i=t) → (j=y ∨ j=c) → False :=
    fun t c m l n => no ⟨t,c,m,l,n⟩
  by_cases e : G i z.2
  · by_cases g : G z.1 j
    · by_cases l : G z.1 z.2
      · exact ⟨e,g,l⟩
      obtain ⟨rfl,rfl⟩ := s.resolve_left l
      exact (test i j ⟨a.symm,b.symm,r,q,h⟩ (.inr rfl) (.inr rfl)).elim
    obtain ⟨rfl,rfl⟩ := r.resolve_left g
    exact (test i z.2 ⟨a.symm,b,s,h,q⟩ (.inr rfl) (.inl rfl)).elim
  obtain ⟨rfl,rfl⟩ := q.resolve_left e
  exact (test z.1 j ⟨a,b.symm,h,s,r⟩ (.inl rfl) (.inr rfl)).elim

theorem boundary (h : gain G x y k) :
    Many k (fly (add G x y) x y) ∧
    ∃ a b, G a b ∧ around (add G x y) x y a b ∧ ¬atLevel G k a b := by
  refine ⟨(necessary h).1,?_⟩
  obtain ⟨i,j,e,⟨D,d,p⟩,u⟩ := h
  apply Classical.byContradiction
  intro no
  let X : Mat R C := fun a b => atLevel G k a b ∨ (D a b ∧ G a b)
  have lift : ∀ a b, atLevel G k a b → X a b := fun _ _ t => .inl t
  have keep : ∀ a b, X a b → Many k (fly X a b) := by
    intro a b h
    by_cases yes : atLevel G k a b
    · exact mono (fun _ t => flySub lift t) (levelGood.2 _ _ yes)
    obtain ⟨r,s⟩ := h.resolve_left yes
    apply mono _ (d.2 a b r)
    intro z f
    obtain ⟨l,m,n⟩ := separate d.1 s (fun w => no ⟨a,b,s,w,yes⟩) f
    exact ⟨f.1,f.2.1,.inr ⟨f.2.2.1,l⟩,.inr ⟨f.2.2.2.1,m⟩,.inr ⟨f.2.2.2.2,n⟩⟩
  exact u ⟨X,⟨fun _ _ h => h.elim (levelGood.1 _ _) And.right,keep⟩,.inr ⟨p,e⟩⟩

theorem pair (p : G x y) (f : fly G x y (i,j))
    (m : Many k (fun a => a ≠ x ∧ G a y ∧ G a j))
    {u v} (a : u=x ∨ u=i) (b : v=y ∨ v=j) : atLevel G k u v := by
  refine rectangle (L:=fun z => G z y ∧ G z j) (T:=fun w => w=y ∨ w=j)
    (x:=x) (y:=y) ?_ ⟨p,f.2.2.1⟩ (.inl rfl) ?_ b ?_
  · rintro _ _ h (rfl|rfl)
    · exact h.1
    exact h.2
  · rcases a with rfl|rfl
    · exact ⟨p,f.2.2.1⟩
    exact ⟨f.2.2.2.1,f.2.2.2.2⟩
  exact push (fun z => (z,j)) (by simp) (fun _ e => ⟨e.2,.inr rfl,e.1.symm,f.2.1⟩) m

theorem protect (p : G x y) (t : twins G x (k+1))
    (raw : Many (k+2) (fly G x y)) (h : around G x y i j) : atLevel G (k+2) i j := by
  obtain ⟨a,b,f,u,v⟩ := h
  have d : G x b := f.2.2.1
  let L := fun z => G z = G x
  by_cases extra : ∃ z, z ≠ x ∧ ¬L z ∧ G z y ∧ G z b
  · obtain ⟨z,g,n,w⟩ := extra
    apply pair p f _ u v
    apply mono _ (addOne z t (fun r => n r.2))
    rintro i (rfl|r)
    · exact ⟨g,w⟩
    exact ⟨r.1,by rw [r.2]; exact p,by rw [r.2]; exact d⟩
  have same : ∀ z, z ≠ x → G z y → G z b → L z :=
    fun z l m n => Classical.byContradiction fun r => extra ⟨z,l,r,m,n⟩
  have la := same a f.1.symm f.2.2.2.1 f.2.2.2.2
  have inc : ∀ z c, L z → G x c → G z c := fun _ c (q : G _ = G x) r => by rw [q]; exact r
  refine rectangle (L:=L) (T:=G x) (x:=x) (y:=y) inc rfl p ?_ ?_ ?_
  · rcases u with rfl|rfl
    · exact rfl
    exact la
  · rcases v with rfl|rfl
    · exact p
    exact d
  by_cases wide : ∃ c, G x c ∧ y ≠ c ∧ b ≠ c
  · obtain ⟨c,g,r,n⟩ := wide
    have prior := push (Q:=fun z : R × C => L z.1 ∧ G x z.2 ∧ x ≠ z.1 ∧ y ≠ z.2 ∧ z.2=b)
      (fun z => (z,b)) (by simp) (fun _ e => ⟨e.2,d,e.1.symm,f.2.1,rfl⟩) t
    exact mono (fun _ e => e.elim (by rintro rfl; exact ⟨la,g,f.1,r⟩)
      (fun q => ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1⟩))
      (addOne (a,c) prior (fun q => n q.2.2.2.2.symm))
  apply mono _ raw
  rintro ⟨z,c⟩ ⟨o,l,r,m,w⟩
  have e : b=c := Classical.byContradiction fun n => wide ⟨c,r,l,n⟩
  subst c
  exact ⟨same _ o.symm m w,r,o,l⟩

theorem global (t : twins (add G x y) x (k+1)) :
    gain G x y (k+2) ↔ Many (k+2) (fly (add G x y) x y) ∧
      ∃ a b, G a b ∧ around (add G x y) x y a b ∧ ¬atLevel G (k+2) a b := by
  refine ⟨boundary,?_⟩
  rintro ⟨r,a,b,p,w,n⟩
  exact ⟨a,b,p,protect (.inr ⟨rfl,rfl⟩) t r w,n⟩

end TwinWing
