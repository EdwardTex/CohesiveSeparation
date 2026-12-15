import PartProfile

/- Local support for a marked pair. A full block has two vertices of every
   color. For endpoint colors one slot denotes the original endpoint.
   Unused private names are isolated. -/
namespace PartBlock
open SilentCore TriangleBlock Part BlockTools
open Cone (Many)
open scoped Classical
variable {V C : Type} {G P D : Dig V} {col : V → C} {t : C → Nat}

abbrev Node (P : Dig V) (C : Type) := Sum V (Mark P × C × Bool)
def paint (col : V → C) : Node P C → C
  | .inl x => col x
  | .inr (_,c,_) => c

noncomputable def slot (col : V → C) (e : Mark P) (c : C) : Bool → Node P C
  | true => .inr (e,c,true)
  | false => if col e.val.1 = c then .inl e.val.1 else
      if col e.val.2 = c then .inl e.val.2 else .inr (e,c,false)

def inside (col : V → C) (e : Mark P) (u : Node P C) :=
  ∃ i, slot col e (paint col u) i = u

def glue (col : V → C) (P G : Dig V) : Dig (Node P C)
  | .inl x, .inl y => G x y
  | x, y => paint col x ≠ paint col y ∧ ∃ e : Mark P, inside col e x ∧ inside col e y

theorem proper (h : Proper col G) : Proper (paint col) (glue col P G) := by
  rintro (x|x) (y|y) m
  · exact h _ _ m
  all_goals exact m.1

theorem sym (s : Sym G) : Sym (glue col P G) := by
  rintro (x|x) (y|y) m
  · exact s _ _ m
  all_goals
    obtain ⟨n,e,a,b⟩ := m
    exact ⟨Ne.symm n,e,b,a⟩

theorem hue (col : V → C) (e : Mark P) (c : C) (i : Bool) :
    paint col (slot col e c i) = c := by
  cases i
  · simp only [slot]; split
    · assumption
    split
    · assumption
    · rfl
  · rfl

theorem withinSlot (col : V → C) (e : Mark P) (c : C) (i : Bool) :
    inside col e (slot col e c i) := by
  unfold inside
  rw [hue]
  exact ⟨_,rfl⟩

theorem atLeft (col : V → C) (e : Mark P) : inside col e (.inl e.val.1) :=
  ⟨false,by simp [slot,paint]⟩

theorem atRight (pr : Proper col P) (e : Mark P) : inside col e (.inl e.val.2) :=
  ⟨false,by simp [slot,paint,pr _ _ e.property.1]⟩

theorem sideOf {x : V} {e : Mark P} (m : inside col e (.inl x)) : side e x := by
  obtain ⟨_|_,m⟩ := m
  · simp only [slot] at m
    split at m
    · exact .inl (Sum.inl.inj m).symm
    split at m
    · exact .inr (Sum.inl.inj m).symm
    contradiction
  contradiction

theorem owns {p : Mark P × C × Bool} {e : Mark P} (m : inside col e (.inr p)) : e = p.1 := by
  obtain ⟨_|_,m⟩ := m
  · simp only [slot] at m
    split at m
    · contradiction
    split at m
    · contradiction
    exact congrArg Prod.fst (Sum.inr.inj m)
  exact congrArg Prod.fst (Sum.inr.inj m)

def fits (t : C → Nat) := ∀ c, t c ≤ 2

theorem two (col : V → C) (e : Mark P) (c : C) {F : Node P C → Prop}
    (ok : ∀ x, inside col e x → paint col x = c → F x) :
    Many 2 F := by
  let f := fun i : Fin 2 => slot col e c (decide (i.val = 0))
  refine ⟨f,fun i => ok _ (withinSlot _ _ _ _) (hue _ _ _ _),?_⟩
  intro i j
  have ne : slot col e c false ≠ slot col e c true := by
    simp only [slot]; split <;> simp; split <;> simp
  by_cases a : i.val = 0 <;> by_cases b : j.val = 0 <;>
    simp [f,a,b,ne,Ne.symm ne] <;> omega

theorem joined (s : Sym G) (inc : ∀ x y, P x y → G x y) {e : Mark P}
    {x y : Node P C} (l : inside col e x) (r : inside col e y)
    (n : paint col x ≠ paint col y) : glue col P G x y := by
  rcases x with x|x <;> rcases y with y|y
  · have b := inc _ _ e.property.1
    rcases sideOf l with rfl|rfl <;> rcases sideOf r with rfl|rfl
    · exact (n rfl).elim
    · exact b
    · exact s _ _ b
    · exact (n rfl).elim
  all_goals exact ⟨n,e,l,r⟩

theorem around (s : Sym G) (inc : ∀ x y, P x y → G x y)
    {x y : Node P C} {e : Mark P} {c : C}
    (l : inside col e x) (r : inside col e y)
    (a : paint col x ≠ c) (b : paint col y ≠ c) :
    Many 2 (fun z => glue col P G x z ∧ glue col P G y z ∧ paint col z = c) := by
  apply two col e c
  intro z h u
  exact ⟨joined s inc l h (by rw [u]; exact a),joined s inc r h (by rw [u]; exact b),u⟩

/- Even if P includes absent edges, a present marked pair has two common
   neighbors in every third color, via its own block. -/
theorem marked (pr : Proper col P) {x y : V} (m : P x y)
    {c : C} (a : col x ≠ c) (b : col y ≠ c) :
    Many 2 (fun z => glue col P G (.inl x) z ∧ glue col P G (.inl y) z ∧ paint col z = c) := by
  let e : Mark P := ⟨(x,y),m,fun u => pr _ _ m (congrArg col u)⟩
  apply two col e c
  rintro (z|z) h u
  · rcases sideOf h with rfl|rfl
    · exact (a u).elim
    · exact (b u).elim
  · exact ⟨⟨fun f => a (f.trans u),e,atLeft col e,h⟩,
      ⟨fun f => b (f.trans u),e,atRight pr e,h⟩,u⟩

theorem extend (s : Sym G) (inc : ∀ x y, P x y → G x y) (le : fits t)
    (old : ∀ x y, G x y → ∀ c, col x ≠ c → col y ≠ c →
      P x y ∨ Many (t c) (fun z => G x z ∧ G y z ∧ col z = c))
    (pr : Proper col P) :
    OK (paint col) (glue col P G) (glue col P G) t := by
  refine ⟨sym s,fun _ _ m => m,?_⟩
  rintro (x|x) (y|y) m c a b
  · rcases old _ _ m c a b with h|h
    · exact weaken (le _) (marked pr h a b)
    · exact push Sum.inl (fun _ _ u => Sum.inl.inj u) (fun _ u => u) h
  all_goals
    obtain ⟨_,e,l,r⟩ := m
    exact weaken (le _) (around s inc l r a b)

def FourParts (C : Type) := ∀ i j k : C, ∃ d, i ≠ d ∧ j ≠ d ∧ k ≠ d
theorem three (p : FourParts C) : ThreeParts C := by
  intro i j
  obtain ⟨d,a,b,_⟩ := p i j i
  exact ⟨d,a,b⟩

theorem privateBound {S : Node P C → Prop} (h : Good (paint col) (glue col P G) t S)
    {p : Mark P × C × Bool} (m : S (.inr p)) (c : C) (a : p.2.1 ≠ c) : t c ≤ 2 := by
  apply bound (xs:=[slot col p.1 c true,slot col p.1 c false]) (h _ m c a)
  rintro y ⟨_,g,d⟩
  have w : inside col p.1 y := by
    cases y <;> obtain ⟨_,e,r,s⟩ := g <;> exact owns r ▸ s
  obtain ⟨i,q⟩ := w
  rw [d] at q
  cases i <;> simp [q]

theorem low (parts : FourParts C) (pt : Positive t)
    {S : Node P C → Prop} (h : Good (paint col) (glue col P G) t S)
    {p : Mark P × C × Bool} (m : S (.inr p)) : fits t := by
  intro c
  by_cases a : p.2.1 = c
  · obtain ⟨d,l,r,n⟩ := parts (col p.1.val.1) (col p.1.val.2) c
    obtain ⟨z,u,g,b⟩ := get (pt d) (h _ m d (show p.2.1 ≠ d by rw [a]; exact n))
    rcases z with z|z
    · obtain ⟨_,e,w,j⟩ := g
      have eq := owns w
      subst e
      rcases sideOf j with rfl|rfl
      · exact (l b).elim
      · exact (r b).elim
    · exact privateBound h u c (fun f => n (f.symm.trans b))
  exact privateBound h m c a

theorem strip (parts : FourParts C) (pt : Positive t) (hi : ¬fits t)
    {R : Dig (Node P C)} (h : OK (paint col) (glue col P G) R t) :
    OK col G (fun x y => R (.inl x) (.inl y)) t ∧
    ∀ p y, ¬R (.inr p) y := by
  have n : ∀ p y, ¬R (.inr p) y :=
    fun p y m => hi (low parts pt (asCore (three parts) pt h) ⟨y,m⟩)
  refine ⟨⟨fun _ _ m => h.1 _ _ m,fun _ _ m => h.2.1 _ _ m,?_⟩,n⟩
  intro x y m c a b
  apply Cone.mapMany (fun z u => z = Sum.inl u) _ _ (h.2.2 _ _ m c a b)
  · rintro (z|p) w
    · exact ⟨z,w,rfl⟩
    · exact (n p _ (h.1 _ _ w.1)).elim
  · exact fun _ _ _ a b => a.trans b.symm

theorem oldOnly {H : Dig V} (x y : Node P C) :
    (glue col P G x y ↔ glue col P H x y) ∨
    ∃ a b, x = .inl a ∧ y = .inl b := by
  rcases x with x|x <;> rcases y with y|y
  · exact .inr ⟨_,_,rfl,rfl⟩
  all_goals exact .inl Iff.rfl

theorem sub {F : Dig V} (h : ∀ x y, G x y → F x y) :
    ∀ a b, glue col P G a b → glue col P F a b := by
  rintro (x|x) (y|y) p
  · exact h _ _ p
  all_goals exact p

theorem untouched {x : V} (n : ∀ y, ¬P x y) (r : ∀ y, ¬P y x)
    (p : Mark P × C × Bool) : ¬glue col P G (.inl x) (.inr p) := by
  rintro ⟨_,e,h,_⟩
  rcases sideOf h with rfl|rfl
  · exact n _ e.property.1
  · exact r _ e.property.1
end PartBlock
