import BlendScale

namespace BlendUnit
open BlendScale

abbrev Edge (V : Type) := V → Prop
abbrev SetE (V : Type) := Edge V → Prop
variable {V : Type} {E e f g B : Edge V} {L R : SetE V}

def drop (A : Edge V) (v : V) : Edge V := fun x => A x ∧ x ≠ v
def hits (L : SetE V) (e : Edge V) := ∃ f g, L f ∧ L g ∧ tri e f g
def full (L : SetE V) (B : Edge V) := ∀ x, B x → L (drop B x)
def covered (L : SetE V) (e : Edge V) :=
  ∃ B i, B i ∧ e = drop B i ∧ full L B
def feasible (L : SetE V) := ∀ e, L e → covered L e ∧ hits L e
def kept (A : SetE V) (e : Edge V) :=
  ∃ L, (∀ f, L f → A f) ∧ feasible L ∧ L e
def two (e B : Edge V) :=
  ∃ x y, e x ∧ B x ∧ e y ∧ B y ∧ x ≠ y

theorem move {M : SetE V} (s : ∀ x, L x → M x) (h : hits L e) : hits M e := by
  obtain ⟨f,g,a,b,c⟩ := h
  exact ⟨f,g,s _ a,s _ b,c⟩

theorem extend {M : SetE V} (s : ∀ x, L x → M x) (h : covered L e) : covered M e := by
  obtain ⟨C,i,a,b,c⟩ := h
  exact ⟨C,i,a,b,fun x m => s _ (c x m)⟩

theorem stable (A : SetE V) : feasible (kept A) := by
  rintro f ⟨M,s,h,k⟩
  have subM : ∀ x, M x → kept A x := fun x a => ⟨M,s,h,a⟩
  exact ⟨extend subM (h f k).1,move subM (h f k).2⟩

theorem flip (h : tri e f g) : tri e g f := by
  obtain ⟨a,⟨x,b,c⟩,d,h⟩ := h
  exact ⟨d,⟨x,c,b⟩,a,fun ⟨i,j,k,l⟩ => h ⟨i,j,l,k⟩⟩

structure Patch (L : SetE V) (E B : Edge V) : Prop where
  many : ∀ x y, ∃ i, E i ∧ i ≠ x ∧ i ≠ y
  main : ∀ i, E i → L (drop B i)
  side : ∀ e, two e B → hits L e

-- Either the two partners already meet in B or the inserted edge can
-- be replaced by an old facet keeping both contacts.
theorem replace {z : V} (hz : E = drop B z)
    (p : Patch L E B) (h : tri e f E) (u : L f) : hits L e := by
  obtain ⟨a,⟨y,fy,dy⟩,⟨x,ex,dx⟩,n⟩ := h
  have bx : B x := (show drop B z x from hz ▸ dx).1
  have byy : B y := (show drop B z y from hz ▸ dy).1
  by_cases t : ∃ i, e i ∧ f i ∧ B i
  · obtain ⟨i,w,v,b⟩ := t
    exact p.side _ ⟨x,i,ex,bx,w,b,fun eq => n ⟨i,w,v,eq ▸ dx⟩⟩
  · obtain ⟨i,k,ix,iy⟩ := p.many x y
    exact ⟨f,drop B i,u,p.main _ k,a,⟨y,fy,byy,Ne.symm iy⟩,
      ⟨x,ex,bx,Ne.symm ix⟩,fun ⟨j,d,c,b⟩ => t ⟨j,d,c,b.1⟩⟩

variable {A : SetE V}
def insert (A : SetE V) (E : Edge V) : SetE V := fun x => A x ∨ x = E

def ready (A : SetE V) (E : Edge V) :=
  ∀ B z, B z → E = drop B z → full (insert A E) B → Patch (kept A) E B

theorem freeze (readyA : ready A E) (ne : e ≠ E) :
    kept (insert A E) e ↔ kept A e := by
  constructor
  · rintro ⟨M,s,h,a⟩
    let L : SetE V := fun x => kept A x ∨ (M x ∧ x ≠ E)
    have old : ∀ x, kept A x → L x := fun _ m => .inl m
    have remain (x : Edge V) (m : M x) (neq : x ≠ E) : L x := .inr ⟨m,neq⟩
    have next (B : Edge V) (i : V) (b : B i) (eq : E = drop B i)
        (q : full M B) : Patch L E B := by
      have p := readyA B i b eq fun j k => s _ (q j k)
      exact ⟨p.many,fun j k => old _ (p.main j k),fun y k => move old (p.side y k)⟩
    refine ⟨L,?_,?_,remain e a ne⟩
    · rintro x (⟨N,t,_,b⟩|⟨m,d⟩)
      · exact t x b
      · exact (s _ m).resolve_right d
    · rintro x (b|⟨m,d⟩)
      · exact ⟨extend old ((stable A) _ b).1,move old ((stable A) _ b).2⟩
      obtain ⟨⟨C,i,ci,eq,q⟩,f,g,mf,mg,t⟩ := h x m
      constructor
      · by_cases u : ∃ j, C j ∧ E = drop C j
        · obtain ⟨j,cj,k⟩ := u
          have mem : E i := by
            rw [k]
            exact ⟨ci,fun r => d (eq.trans (by rw [r,← k]))⟩
          exact extend old ((stable A) _ (eq.symm ▸
            (readyA C j cj k fun y z => s _ (q y z)).main i mem)).1
        · exact ⟨C,i,ci,eq,fun j b => remain _ (q j b) (fun k => u ⟨j,b,k.symm⟩)⟩
      · have fix (y : Edge V) (my : M y) (me : M E) (t' : tri x y E) : hits L x := by
          have neq : y ≠ E := by
            intro k
            obtain ⟨j,a1,a2⟩ := t'.1
            exact t'.2.2.2 ⟨j,a1,a2,k ▸ a2⟩
          obtain ⟨D,j,b,k,w⟩ := (h _ me).1
          exact replace k (next D j b k w) t' (remain _ my neq)
        by_cases b : f = E
        · exact fix g mg (b ▸ mf) (b ▸ flip t)
        by_cases c : g = E
        · exact fix f mf (c ▸ mg) (c ▸ t)
        exact ⟨f,g,remain _ mf b,remain _ mg c,t⟩
  · rintro ⟨M,s,h,a⟩
    exact ⟨M,fun y w => .inl (s y w),h,a⟩

end BlendUnit
