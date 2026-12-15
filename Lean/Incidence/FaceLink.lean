import FaceThree

/- The external family after pinning an edited record. It may contain
   forbidden singletons, for points which cannot join the anchor. -/
namespace FaceLink
open DeltaFamily FaceCount FaceProduct FaceBranch FaceShadow Cone
open Mass (num)
variable {V : Type} {P F C : Family V} {D : List V} {E W X Y U : SetOf V}
  {p w d m q k n : Nat}

def away (E X : SetOf V) := ∀ x, X x → ¬E x
def link (P : Family V) (E : SetOf V) : Family V :=
  fun X => away E X ∧ P (union E X)
def limit (D : List V) (m : Nat) (P : Family V) := ∀ X, P X → num D X ≤ m

theorem strip (a : away E X) : rest (union E X) E = X :=
  antisym (fun _ t => t.1.resolve_left t.2) (fun _ t => ⟨.inr t,a _ t⟩)

theorem attach (a : sub E W) : union E (rest W E) = W := by
  refine antisym (fun _ t => t.elim (a _) And.left) ?_
  intro x t
  by_cases h : E x
  · exact .inl h
  exact .inr ⟨t,h⟩

theorem size (a : away E X) : num D (union E X) = num D E + num D X := by
  rw [splitSize D (A:=E) (B:=union E X) (fun _ t => .inl t),strip a]

theorem down (h : hereditary P) : hereditary (link P E) :=
  fun _ _ i f => ⟨fun _ t => f.1 _ (i _ t),h _ _ (fun x t => t.imp_right (i x)) f.2⟩

theorem project (a : sub E W) (f : P W) : link P E (rest W E) :=
  ⟨fun _ t => t.2,by rwa [attach a]⟩

theorem cap (g : Ground D) (l : limit D m P) : top P D m := by
  intro W w i
  refine ⟨w,fun Y f j => ?_⟩
  have t := Mass.mono D (fun x _ => j x)
  have v := l _ f
  have eq := same g j (by omega)
  exact eq ▸ reflSub W

theorem linkLimit (h : limit D (num D E+m) P) : limit D m (link P E) := by
  intro X f
  have a := h _ f.2
  rw [size f.1] at a
  omega

theorem width (g : Ground D) (h : hereditary P) (b : bounded D w P)
    (hw : 1 ≤ w) : bounded D w (link P E) := by
  intro X t
  by_cases a : away E X
  · obtain ⟨Y,l,j,n⟩ := b (union E X) (fun f => t ⟨a,f⟩)
    refine ⟨rest Y E,Nat.le_trans (Mass.mono D (fun _ _ f => f.1)) l,
      fun _ f => (j _ f.1).resolve_left f.2,?_⟩
    intro f
    refine n (h _ _ ?_ f.2)
    intro x i
    by_cases e : E x
    · exact .inl e
    exact .inr ⟨i,e⟩
  obtain ⟨x,u⟩ := Classical.not_forall.mp a
  obtain ⟨i,l⟩ := Classical.not_imp.mp u
  let O := fun _ : V => False
  have z : num D O=0 := by simp [num,MoonBound.inside,O]
  exact ⟨put O x,by rw [plus g O (fun t => t.elim : ¬O x),z]; exact hw,
    fun _ t => t.elim False.elim (fun r => r.symm ▸ i),fun f => l (f.1 _ (.inr rfl))⟩

theorem maximalLink (f : link P E X) :
    maximal (link P E) X ↔ birth P E (union E X) := by
  rw [birthIff]
  constructor
  · intro m
    refine ⟨⟨f.2,?_⟩,fun _ t => .inl t⟩
    intro Y y i x t
    have a : sub E Y := fun _ u => i _ (.inl u)
    by_cases l : E x
    · exact .inl l
    exact .inr (m.2 _ (project a y) (fun _ u => ⟨i _ (.inr u),f.1 _ u⟩) _ ⟨t,l⟩)
  rintro ⟨m,_⟩
  exact ⟨f,fun _ y i _ t => (m.2 _ y.2 (fun x u => u.imp_right (i x))
    _ (.inr t)).resolve_left (y.1 _ t)⟩

theorem count : Many n (birth P E) ↔ Many n (maximal (link P E)) := by
  constructor
  · apply mapMany (fun W X => W = union E X)
    · intro W t
      obtain ⟨m,i⟩ := birthIff.mp t
      exact ⟨_,(maximalLink (project i m.1)).mpr (by rwa [attach i]),(attach i).symm⟩
    exact fun _ _ _ l j => l.trans j.symm
  apply mapMany (fun X W => X = rest W E)
  · intro X t
    exact ⟨_,(maximalLink t.1).mp t,(strip t.1.1).symm⟩
  exact fun _ _ _ l j => l.trans j.symm

def cert (D : List V) (d m k : Nat) (F : Family V) :=
  ∃ C : Family V, (∃ W, C W) ∧ (∀ W, C W → F W ∧ num D W = m) ∧
    ∀ W, C W → ∀ X, sub X W → num D X = d → Many k (fun T => C T ∧ sub X T)

/-- Both directions count distinct extensions, for arbitrary k and gap. -/
theorem certificate :
    feasible D E (num D E+d) (num D E+m) k P ↔ cert D d m k (link P E) := by
  constructor
  · rintro ⟨C,⟨W,w⟩,a,b⟩
    let R := fun X => away E X ∧ C (union E X)
    have j (Y) (t : C Y) : R (rest Y E) :=
      ⟨fun _ f => f.2,by rwa [attach (a _ t).1]⟩
    refine ⟨R,⟨_,j W w⟩,?_,?_⟩
    · intro U u
      have z := (a _ u.2).2
      exact ⟨⟨u.1,z.1⟩,Nat.add_left_cancel ((size u.1).symm.trans z.2)⟩
    intro U u X i l
    have g : away E X := fun _ h => u.1 _ (i _ h)
    have t := b _ u.2 (union E X) (fun _ h => .inl h) (fun x h => h.imp_right (i x))
      (by rw [size g,l])
    refine mapMany (fun Y T => Y=union E T) ?_ (fun _ _ _ h v => h.trans v.symm) t
    rintro Y ⟨y,h⟩
    exact ⟨_,⟨j _ y,fun _ v => ⟨h _ (.inr v),g _ v⟩⟩,(attach (a _ y).1).symm⟩
  rintro ⟨C,⟨W,w⟩,a,b⟩
  let R := fun Y => sub E Y ∧ C (rest Y E)
  have j (U) (u : C U) : R (union E U) :=
    ⟨fun _ h => .inl h,by rwa [strip (a _ u).1.1]⟩
  refine ⟨R,⟨_,j _ w⟩,?_,?_⟩
  · intro Y y
    have l := a _ y.2
    exact ⟨y.1,by have := l.1.2; rwa [attach y.1] at this,by rw [splitSize D y.1,l.2]⟩
  intro Y y X g i l
  have t := b _ y.2 (rest X E) (fun _ v => ⟨i _ v.1,v.2⟩)
    (Nat.add_left_cancel ((splitSize D g).symm.trans l))
  refine mapMany (fun U T => U=rest T E) ?_ (fun _ _ _ h v => h.trans v.symm) t
  rintro U ⟨u,h⟩
  refine ⟨_,⟨j _ u,?_⟩,(strip (a _ u).1.1).symm⟩
  intro x v
  by_cases e : E x
  · exact .inl e
  exact .inr (h _ ⟨v,e⟩)

end FaceLink
