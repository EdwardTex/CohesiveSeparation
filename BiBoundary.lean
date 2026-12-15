import BiLoss
import ButterflyBlock

/- One birth in the lattice of closed bicliques, allowing empty shores. -/
namespace BiBoundary
open DeltaFamily BiLoss ButterflyBlock Cone BlockTools
variable {R C : Type} {G H : Mat R C} {x i : R} {y j : C} {k : Nat}

def born (H : Mat R C) (x : R) (y : C) (L : SetOf R) (T : SetOf C) :=
  closed H L T ∧ L x ∧ T y
def singleBirth (H : Mat R C) (x : R) (y : C) :=
  ∀ L T U V, born H x y L T → born H x y U V → L = U ∧ T = V
def box (H : Mat R C) (x : R) (y : C) :=
  ∀ a b, H a y → H x b → H a b
def intact (G : Mat R C) (x : R) (y : C) :=
  ∀ L T, closed G L T → closed (add G x y) L T

theorem edge {L T} (h : closed H L T) (a : L i) (b : T j) : H i j := by
  rw [h.1] at a
  exact a _ b

theorem top (p : H x y) : born H x y (rows H (H x)) (H x) := by
  refine ⟨⟨rfl,antisym (fun b e a h => h b e) (fun b e => e x (reflSub _))⟩,reflSub _,p⟩

theorem bottom (p : H x y) :
    born H x y (BiLoss.flip H y) (rows (BiLoss.flip H) (BiLoss.flip H y)) :=
  ⟨⟨(top (H:=BiLoss.flip H) (x:=y) (y:=x) p).1.2,rfl⟩,p,reflSub _⟩

theorem extrema (h : box H x y) {L T} (m : born H x y L T) :
    L = BiLoss.flip H y ∧ T = H x := by
  have a : DeltaFamily.sub L (BiLoss.flip H y) := fun _ u => edge (H:=H) m.1 u m.2.2
  have b : DeltaFamily.sub T (H x) := fun _ u => edge m.1 m.2.1 u
  refine ⟨antisym a ?_,antisym b ?_⟩
  · intro i u
    rw [m.1.1]
    exact fun j v => h _ _ u (b _ v)
  · intro j u
    rw [m.1.2]
    exact fun i v => h _ _ (a _ v) u

theorem unique (p : H x y) : singleBirth H x y ↔ box H x y := by
  constructor
  · intro h i j a b
    have t := (h _ _ _ _ (bottom p) (top p)).1
    exact (show rows H (H x) i from t ▸ (show BiLoss.flip H y i from a)) j b
  · intro h L T U V l u
    obtain ⟨a,b⟩ := extrema h l
    obtain ⟨c,d⟩ := extrema h u
    exact ⟨a.trans c.symm,b.trans d.symm⟩

def spare (G : Mat R C) (x : R) (y : C) :=
  ∃ a, a ≠ x ∧ ¬ G a y ∧ DeltaFamily.sub (G x) (G a)

theorem spareIff : spare G x y ↔ ¬safe G x y (G x) := by
  unfold spare safe
  exact ⟨fun ⟨a,n,u,t⟩ h => u (h _ t n),fun h => Classical.byContradiction
    fun w => h fun a t n => Classical.byContradiction fun u => w ⟨a,n,u,t⟩⟩

theorem backups (m : ¬G x y) :
    intact G x y ↔ spare G x y ∧ spare (BiLoss.flip G) y x := by
  rw [spareIff,spareIff,← not_or,← existsLoss m]
  exact ⟨fun h ⟨_,_,q,n⟩ => n (h _ _ q),
         fun h L T q => Classical.byContradiction fun n => h ⟨L,T,q,n⟩⟩

/- Every edge of a complete rectangle has the same butterfly inventory
   up to independent permutations of its two shores. -/
open scoped Classical
noncomputable def exch {V : Type} (a b z : V) := if z = a then b else if z = b then a else z
theorem twice {V : Type} (a b z : V) : exch a b (exch a b z) = z := by
  unfold exch
  grind
theorem move {V : Type} {a b z : V} {P : SetOf V} (s : P a) (_t : P b)
    (u : P z) (n : a ≠ z) : P (exch a b z) ∧ b ≠ exch a b z := by
  unfold exch
  grind

theorem rectangle {L : SetOf R} {T : SetOf C}
    (inc : ∀ a b, L a → T b → G a b) (s : L x) (t : T y) (u : L i) (v : T j)
    (p : Many k (fun z : R × C => L z.1 ∧ T z.2 ∧ x ≠ z.1 ∧ y ≠ z.2)) :
    atLevel G k i j := by
  refine ⟨fun a b => L a ∧ T b,⟨fun a b h => inc a b h.1 h.2,?_⟩,u,v⟩
  intro a b h
  apply push (fun z : R × C => (exch x a z.1,exch y b z.2)) _ _ p
  · intro z w e
    have q := congrArg (fun r : R × C => (exch x a r.1,exch y b r.2)) e
    simpa only [twice] using q
  · rintro z ⟨l,r,n,m⟩
    obtain ⟨c,d⟩ := move s h.1 l n
    obtain ⟨f,g⟩ := move t h.2 r m
    exact ⟨d,g,⟨h.1,f⟩,⟨c,h.2⟩,c,f⟩

def oldPart (G : Mat R C) (x : R) (y : C) (i : R) (j : C) :=
  G i j ∧ (i = x ∨ G i y) ∧ (j = y ∨ G x j)

def gain (G : Mat R C) (x : R) (y : C) (k : Nat) :=
  ∃ i j, G i j ∧ atLevel (add G x y) k i j ∧ ¬ atLevel G k i j

theorem levelGood : Feasible G (atLevel G k) k := by
  constructor
  · rintro a b ⟨D,f,h⟩
    exact f.1 _ _ h
  · rintro a b ⟨D,f,h⟩
    exact mono (fun _ h => flySub (H:=atLevel G k) (fun _ _ u => ⟨D,f,u⟩) h)
      (f.2 _ _ h)

theorem incident {D : Mat R C} {z : R × C} (h : ∀ a b, D a b → add G x y a b)
    (n : G i j) (f : fly D i j z) :
    oldPart G x y i j ∨ (G i z.2 ∧ G z.1 j ∧ G z.1 z.2) := by
  obtain ⟨_,_,p,q,t⟩ := f
  have a := h _ _ p
  have b := h _ _ q
  have c := h _ _ t
  unfold add at a b c
  unfold oldPart
  grind

theorem necessary (h : gain G x y k) :
    Many k (fly (add G x y) x y) ∧
    ∃ a b, oldPart G x y a b ∧ ¬atLevel G k a b := by
  obtain ⟨i,j,e,⟨D,d,p⟩,u⟩ := h
  have use : D x y := Classical.byContradiction fun n => u ⟨D,⟨fun a b h =>
    (d.1 _ _ h).resolve_right (by rintro ⟨rfl,rfl⟩; exact n h),d.2⟩,p⟩
  refine ⟨mono (fun _ h => flySub d.1 h) (d.2 _ _ use),?_⟩
  apply Classical.byContradiction
  intro no
  let X : Mat R C := fun a b => atLevel G k a b ∨ (D a b ∧ G a b)
  have lift : ∀ a b, atLevel G k a b → X a b := fun _ _ h => .inl h
  have keep : ∀ a b, X a b → Many k (fly X a b) := by
    intro a b h
    by_cases yes : atLevel G k a b
    · exact mono (fun _ t => flySub lift t) (levelGood.2 _ _ yes)
    obtain ⟨r,s⟩ := h.resolve_left yes
    apply mono _ (d.2 a b r)
    intro z f
    obtain ⟨l,m,n⟩ := (incident d.1 s f).resolve_left (fun w => no ⟨a,b,w,yes⟩)
    exact ⟨f.1,f.2.1,.inr ⟨f.2.2.1,l⟩,.inr ⟨f.2.2.2.1,m⟩,.inr ⟨f.2.2.2.2,n⟩⟩
  exact u ⟨X,⟨fun a b h => h.elim (levelGood.1 _ _) And.right,keep⟩,.inr ⟨p,e⟩⟩

theorem one (u : singleBirth (add G x y) x y) :
    gain G x y k ↔ Many k (fly (add G x y) x y) ∧
    ∃ a b, oldPart G x y a b ∧ ¬atLevel G k a b := by
  refine ⟨necessary,?_⟩
  rintro ⟨w,i,j,h,n⟩
  have a : add G x y x y := .inr ⟨rfl,rfl⟩
  have b := (unique a).mp u
  refine ⟨i,j,h.1,rectangle (L:=BiLoss.flip (add G x y) y) (T:=add G x y x)
    b a a ?_ ?_ (mono ?_ w),n⟩
  · exact h.2.1.elim (fun e => e.symm ▸ a) Or.inl
  · exact h.2.2.elim (fun e => e.symm ▸ a) Or.inl
  · exact fun _ f => ⟨f.2.2.2.1,f.2.2.1,f.1,f.2.1⟩

end BiBoundary
