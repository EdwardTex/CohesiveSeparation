import FaceTriple

/- Products of independent regions of the physical obstruction relation.
   Maximality here is only on the vertices used by the chosen rows. -/
namespace FaceMix
open DeltaFamily FaceCount FaceProduct FaceCube Cone BlockTools Mass
variable {V : Type} {P C : Family V} {D : List V} {X I J A B U W : SetOf V}
  {x y z : V} {n m : Nat}

def occurs3 (P : Family V) (x y z : V) := ∃ W, P W ∧ W x ∧ W y ∧ W z

def ternary (P : Family V) :=
  ∀ W : SetOf V, (∀ x y z, W x → W y → W z → occurs3 P x y z) → P W

def triple (C : Family V) (x y z : V) :=
  used C x ∧ used C y ∧ used C z ∧ ¬occurs3 C x y z

theorem swap (t : triple C x y z) : triple C y x z := by
  refine ⟨t.2.1,t.1,t.2.2.1,?_⟩
  rintro ⟨_,p,a,b,c⟩
  exact t.2.2.2 ⟨_,p,b,a,c⟩

theorem flip (t : triple C x y z) : triple C x z y := by
  refine ⟨t.1,t.2.2.1,t.2.1,?_⟩
  rintro ⟨_,p,a,b,c⟩
  exact t.2.2.2 ⟨_,p,a,c,b⟩

theorem ban (t : triple C x y z) (a : C W) (b : W x) (c : W y) : ¬W z :=
  fun e => t.2.2.2 ⟨_,a,b,c,e⟩

theorem list3 (d : Ground D) (le : num D W ≤ 3) (h : ∃ x, W x) :
    ∃ x y z, W x ∧ W y ∧ W z ∧ ∀ v, W v → v=x ∨ v=y ∨ v=z := by
  let L := MoonBound.inside D W
  have mem : ∀ v, v ∈ L ↔ W v := fun v => ⟨fun g => (Mass.mem.mp g).2,
    fun g => Mass.mem.mpr ⟨d.all _,g⟩⟩
  change L.length ≤ 3 at le
  obtain ⟨a,t⟩ := h
  have f := (mem a).mpr t
  generalize L = l at mem le f
  match l with
  | [] => simp at f
  | [x] =>
    simp at mem
    exact ⟨x,x,x,(mem x).mp rfl,(mem x).mp rfl,(mem x).mp rfl,fun _ g => .inl ((mem _).mpr g)⟩
  | [x,y] =>
    simp at mem
    exact ⟨x,y,y,(mem x).mp (.inl rfl),(mem y).mp (.inr rfl),(mem y).mp (.inr rfl),
      fun _ g => ((mem _).mpr g).imp_right Or.inl⟩
  | [x,y,z] =>
    simp at mem
    exact ⟨x,y,z,(mem x).mp (.inl rfl),(mem y).mp (.inr (.inl rfl)),(mem z).mp (.inr (.inr rfl)),
      fun _ g => (mem _).mpr g⟩
  | _::_::_::_::_ => simp at le

theorem ofWidth (d : Ground D) (h : hereditary P) (width : bounded D 3 P)
    (f : ∃ Y, P Y) : ternary P := by
  intro W p
  apply Classical.byContradiction
  intro b
  obtain ⟨Y,l,i,u⟩ := width W b
  have a : ∃ x, Y x := by
    obtain ⟨Z,t⟩ := f
    exact Classical.byContradiction fun n => u (h _ _ (fun _ j => (n ⟨_,j⟩).elim) t)
  obtain ⟨x,y,z,g,j,k,m⟩ := list3 d l a
  obtain ⟨T,t,r,s,v⟩ := p x y z (i _ g) (i _ j) (i _ k)
  apply u (h _ _ _ t)
  intro q w
  rcases m _ w with e|e|e <;> subst q <;> assumption

def region (C : Family V) (I : SetOf V) :=
  ∀ x y z, triple C x y z → I x → I y

def fixed (C P : Family V) (X : SetOf V) : Family V :=
  fun W => P W ∧ sub X W ∧ sub W (used C) ∧ ∀ Y, P Y → sub W Y → ∀ x, used C x → Y x → W x

def agree (I A B : SetOf V) := ∀ x, I x → (A x ↔ B x)

def mix (I A B : SetOf V) : SetOf V := fun x => (I x ∧ A x) ∨ (¬I x ∧ B x)

theorem self (I A : SetOf V) : agree I A A := fun _ _ => Iff.rfl

theorem inside (i : I x) : mix I A B x ↔ A x :=
  ⟨fun a => a.elim And.right (fun b => (b.1 i).elim),fun a => .inl ⟨i,a⟩⟩

theorem outside (i : ¬I x) : mix I A B x ↔ B x :=
  ⟨fun a => a.elim (fun b => (i b.1).elim) And.right,fun a => .inr ⟨i,a⟩⟩

theorem fromRow (ok : ∀ W, C W → maximal P W ∧ sub X W) (p : C A) : fixed C P X A :=
  ⟨(ok _ p).1.1,(ok _ p).2,fun _ v => ⟨_,p,v⟩,fun Y q j x _ => (ok _ p).1.2 Y q j x⟩

theorem feasible (h : ternary P) (ok : ∀ W, C W → P W) (reg : region C I)
    (a : P A) (b : P B) (u : sub A (used C)) (v : sub B (used C)) : P (mix I A B) := by
  have use (x) (p : mix I A B x) : used C x :=
    p.elim (fun g => u _ g.2) (fun g => v _ g.2)
  apply h
  intro x y z r s t
  by_cases f : occurs3 C x y z
  · obtain ⟨W,p,i,j,k⟩ := f
    exact ⟨W,ok W p,i,j,k⟩
  have g : triple C x y z := ⟨use x r,use y s,use z t,f⟩
  by_cases i : I x
  · exact ⟨_,a,(inside i).mp r,(inside (reg _ _ _ g i)).mp s,
      (inside (reg _ _ _ (flip g) i)).mp t⟩
  exact ⟨_,b,(outside i).mp r,(outside (fun l => i (reg _ _ _ (swap g) l))).mp s,
    (outside (fun l => i (reg _ _ _ (swap (flip g)) l))).mp t⟩

def independent (C P : Family V) (I : SetOf V) :=
  ∀ {A B}, P A → P B → sub A (used C) → sub B (used C) → P (mix I A B)

theorem combineWith (her : hereditary P)
    (reg : independent C P I) (a : fixed C P X A) (b : fixed C P X B) :
    fixed C P X (mix I A B) := by
  have u := a.2.2.1
  have v := b.2.2.1
  refine ⟨reg a.1 b.1 u v,?_,fun _ p =>
    p.elim (fun g => u _ g.2) (fun g => v _ g.2),?_⟩
  · intro x p
    by_cases i : I x
    · exact (inside i).mpr (a.2.1 _ p)
    exact (outside i).mpr (b.2.1 _ p)
  intro Y t j x l m
  let Z := fun y => Y y ∧ used C y
  have z : P Z := her _ _ (fun _ q => q.1) t
  have q : sub Z (used C) := fun _ g => g.2
  by_cases i : I x
  · apply (inside i).mpr
    refine a.2.2.2 _ (reg z a.1 q u) ?_ x l (.inl ⟨i,m,l⟩)
    intro y g
    by_cases n : I y
    · exact .inl ⟨n,j _ (.inl ⟨n,g⟩),u _ g⟩
    exact .inr ⟨n,g⟩
  apply (outside i).mpr
  refine b.2.2.2 _ (reg b.1 z v q) ?_ x l (.inr ⟨i,m,l⟩)
  intro y g
  by_cases n : I y
  · exact .inl ⟨n,g⟩
  exact .inr ⟨n,j _ (.inr ⟨n,g⟩),v _ g⟩

theorem combine (h : ternary P) (her : hereditary P) (ok : ∀ W, C W → P W)
    (reg : region C I) (a : fixed C P X A) (b : fixed C P X B) :
    fixed C P X (mix I A B) :=
  combineWith her (feasible h ok reg) a b

theorem extend (d : Ground D) (her : hereditary P) (l : Many n (fixed C P X)) :
    Many n (tops P X) := by
  refine mapMany (fun W Y => fixed C P X W ∧ P Y ∧ sub W Y) ?_ ?_ l
  · intro W w
    have t := NetDelta.complete her d.all w.1
    exact ⟨_,⟨t.1,comp w.2.1 t.2⟩,w,t.1.1,t.2⟩
  rintro A B Y ⟨a,p,i⟩ ⟨b,_,j⟩
  exact antisym (fun _ g => b.2.2.2 _ p j _ (a.2.2.1 _ g) (i _ g))
    (fun _ g => a.2.2.2 _ p i _ (b.2.2.1 _ g) (j _ g))

/-- Replace a common region by any of m distinct local patterns.
    The optional second common region is carried along. -/
theorem expandWith (her : hereditary P) (ok : ∀ W, C W → maximal P W ∧ sub X W)
    (reg : independent C P I) (dis : ∀ x, J x → ¬I x) {pat : SetOf V → Prop}
    (choices : Many m pat) (row : ∀ A, pat A → C A)
    (sep : ∀ A B, pat A → pat B → agree I A B → A = B) (pos : 0 < n)
    (l : Many n (fun T => fixed C P X T ∧ agree I U T ∧ agree J W T)) :
    Many (m*n) (fun T => fixed C P X T ∧ agree J W T) := by
  obtain ⟨f,a,b⟩ := choices
  let Q := fun i T => (fixed C P X T ∧ agree J W T) ∧ agree I (f i) T
  have count (i) : Many n (Q i) := by
    refine mapMany (fun T Z => agree I U T ∧ mix I (f i) T = Z) ?_ ?_ l
    · rintro T ⟨t,y,z⟩
      have g := combineWith her reg
        (fromRow ok (row _ (a i))) t
      exact ⟨_,⟨⟨g,fun x j => (z _ j).trans (outside (dis _ j)).symm⟩,
        fun x j => (inside j).symm⟩,y,rfl⟩
    rintro R S _ ⟨u,rfl⟩ ⟨v,e⟩
    apply funext; intro x; apply propext
    by_cases p : I x
    · exact (u _ p).symm.trans (v _ p)
    have t : mix I (f i) R x ↔ mix I (f i) S x := by rw [e]
    exact (outside p).symm.trans (t.trans (outside p))
  have distinct (i j T) (g : Q i T) (r : Q j T) : i = j :=
    b _ _ (sep _ _ (a i) (a j) (fun x p => (g.2 x p).trans (r.2 x p).symm))
  exact BlockTools.mono (fun _ t => t.elim fun _ p => p.1)
    (FaceBranch.multiply (Q:=Q) pos count distinct)

theorem expand (h : ternary P) (her : hereditary P) (ok : ∀ W, C W → maximal P W ∧ sub X W)
    (reg : region C I) (dis : ∀ x, J x → ¬I x) {pat : SetOf V → Prop}
    (choices : Many m pat) (row : ∀ A, pat A → C A)
    (sep : ∀ A B, pat A → pat B → agree I A B → A = B) (pos : 0 < n)
    (l : Many n (fun T => fixed C P X T ∧ agree I U T ∧ agree J W T)) :
    Many (m*n) (fun T => fixed C P X T ∧ agree J W T) :=
  expandWith her ok (feasible h (fun _ p => (ok _ p).1.1) reg) dis choices row sep pos l

theorem finishWith (d : Ground D) (her : hereditary P)
    (ok : ∀ W, C W → maximal P W ∧ sub X W)
    (reg : independent C P I) {pat : SetOf V → Prop}
    (choices : Many m pat) (row : ∀ A, pat A → C A)
    (sep : ∀ A B, pat A → pat B → agree I A B → A = B) (pos : 0 < n)
    (l : Many n (fun T => fixed C P X T ∧ agree I U T)) :
    Many (m*n) (tops P X) := by
  have y := expandWith (U:=U) (J:=fun _ => False) (W:=U) her ok reg
    (fun _ p => p.elim) choices row sep pos
    (BlockTools.mono (fun _ v => ⟨v.1,v.2,fun _ p => p.elim⟩) l)
  exact extend d her (BlockTools.mono (fun _ q => q.1) y)

theorem finish (d : Ground D) (h : ternary P) (her : hereditary P)
    (ok : ∀ W, C W → maximal P W ∧ sub X W)
    (reg : region C I) {pat : SetOf V → Prop}
    (choices : Many m pat) (row : ∀ A, pat A → C A)
    (sep : ∀ A B, pat A → pat B → agree I A B → A = B) (pos : 0 < n)
    (l : Many n (fun T => fixed C P X T ∧ agree I U T)) :
    Many (m*n) (tops P X) :=
  finishWith d her ok (feasible h (fun _ p => (ok _ p).1.1) reg) choices row sep pos l

/-- If a used point cannot be added to a maximal row, a pair
    already present in it blocks the addition. -/
theorem blocker (h : ternary P) (ok : ∀ W, C W → maximal P W)
    (a : C W) (v : used C x) (b : ¬W x) :
    ∃ y z, W y ∧ W z ∧ triple C x y z := by
  apply Classical.byContradiction
  intro no
  have t (y z) (i : W y) (j : W z) : occurs3 C x y z :=
    Classical.byContradiction fun p => no ⟨y,z,i,j,v,⟨W,a,i⟩,⟨W,a,j⟩,p⟩
  have good : P (put W x) := by
    apply h
    rintro u y z (l|rfl) (i|rfl) (j|rfl)
    · exact ⟨_,(ok _ a).1,l,i,j⟩
    · obtain ⟨_,c,s,g,f⟩ := t _ _ l i
      exact ⟨_,(ok _ c).1,g,f,s⟩
    · obtain ⟨_,c,s,g,f⟩ := t _ _ l j
      exact ⟨_,(ok _ c).1,g,s,f⟩
    · obtain ⟨_,c,s,g,_⟩ := t _ _ l l
      exact ⟨_,(ok _ c).1,g,s,s⟩
    · obtain ⟨_,c,s,g,f⟩ := t _ _ i j
      exact ⟨_,(ok _ c).1,s,g,f⟩
    · obtain ⟨_,c,s,g,_⟩ := t _ _ i i
      exact ⟨_,(ok _ c).1,s,g,s⟩
    · obtain ⟨_,c,s,g,_⟩ := t _ _ j j
      exact ⟨_,(ok _ c).1,s,s,g⟩
    obtain ⟨_,c,s⟩ := v
    exact ⟨_,(ok _ c).1,s,s,s⟩
  exact b ((ok _ a).2 _ good (fun _ p => .inl p) _ (.inr rfl))

end FaceMix
