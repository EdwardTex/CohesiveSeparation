import PartProfile

/- A seven-vertex gadget per directed site. The only editable edges
   join an a to a b. The color-C incidence constraints pair up a and b. -/
namespace PartCore
open Part SilentCore BlockTools
open Cone (Many)
inductive Color | A | B | C deriving DecidableEq
inductive Role | a | b | l | r | u | v | w deriving DecidableEq
open Role Color
variable {V : Type} {G : Dig V} {t : Color → Nat}

def paint : Role → Color
  | a | l => A
  | b | r => B
  | _ => C
def fixed : Role → Role → Prop
  | a, r | r, a | l, b | b, l => True
  | a, u | u, a | a, v | v, a | b, u | u, b | b, v | v, b => True
  | l, w | w, l | r, w | w, r => True
  | _, _ => False

abbrev Node (V : Type) := V × Role
def col (x : Node V) := paint x.2
def net (G : Dig V) (x y : Node V) :=
  (x.1 = y.1 ∧ fixed x.2 y.2) ∨ (x.2 = a ∧ y.2 = b ∧ G x.1 y.1) ∨
    (x.2 = b ∧ y.2 = a ∧ G y.1 x.1)

theorem sym : TriangleBlock.Sym (net G) := by
  have h : ∀ i j, fixed i j → fixed j i := by intro i j; cases i <;> cases j <;> simp [fixed]
  unfold TriangleBlock.Sym net
  grind

theorem proper : Proper col (net G) := by
  have h : ∀ i j, fixed i j → paint i ≠ paint j := by
    intro i j; cases i <;> cases j <;> simp [fixed,paint]
  rintro i j (⟨_,p⟩|⟨p,q,_⟩|⟨p,q,_⟩)
  · exact h _ _ p
  all_goals simp [col,p,q,paint]

theorem cAdj {i j : Node V} (h : net G i j) (c : col j = C) :
    i.1 = j.1 ∧ fixed i.2 j.2 := by
  rcases h with h|⟨_,e,_⟩|⟨_,e,_⟩
  · exact h
  all_goals simp [col,e,paint] at c

theorem free (irr : ∀ i, ¬G i i) :
    ∀ x y z, net G x y → net G x z → ¬net G y z := by
  have aux : ∀ x y z, fixed x y → fixed x z → ¬fixed y z := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [fixed]
  have n : ∀ i j, G i j → i ≠ j := by rintro _ _ h rfl; exact irr _ h
  have d : ∀ i, ¬fixed i i := by intro i; cases i <;> simp [fixed]
  intro x y z
  unfold net
  grind

def low (_c : Color) := 1
def high : Color → Nat
  | C => 2
  | _ => 1

theorem allLow (G : Dig V) (x : Node V) : core col (net G) low x := by
  have base : ∀ i d, paint i ≠ d → ∃ j, fixed i j ∧ paint j = d := by
    intro i d
    cases i <;> cases d <;> simp [paint]
    all_goals first | exact ⟨a,trivial,rfl⟩ | exact ⟨b,trivial,rfl⟩ | exact ⟨l,trivial,rfl⟩ |
      exact ⟨r,trivial,rfl⟩ | exact ⟨u,trivial,rfl⟩ | exact ⟨w,trivial,rfl⟩
  refine ⟨fun _ => True,trivial,?_⟩
  rintro ⟨i,p⟩ _ d n
  obtain ⟨j,h,e⟩ := base _ _ n
  exact one (v:=(i,j)) ⟨trivial,.inl ⟨rfl,h⟩,e⟩

theorem touches {S : Node V → Prop} (pt : Positive t) (h : Good col (net G) t S)
    {x} (m : S x) (d : Color) : ∃ y, S y ∧ col y = d := by
  by_cases e : col x = d
  · exact ⟨_,m,e⟩
  obtain ⟨y,p,_,q⟩ := get (pt d) (h _ m d e)
  exact ⟨_,p,q⟩

theorem endpoints {S : Node V → Prop} (pt : Positive t) (h : Good col (net G) t S)
    {i : V} {p : Role} (m : S (i,p)) (c : paint p = C) (d : Color) (n : C ≠ d) :
    ∃ j, S (i,j) ∧ fixed j p ∧ paint j = d ∧ t d ≤ 1 := by
  have q := h _ m d (show paint p ≠ d by rw [c]; exact n)
  obtain ⟨⟨z,j⟩,s,e,eq⟩ := get (pt d) q
  obtain ⟨rfl,f⟩ : z = i ∧ fixed j p := cAdj (sym _ _ e) c
  refine ⟨j,s,f,eq,single (z,j) q ?_⟩
  rintro ⟨y,k⟩ ⟨_,g,bk⟩
  obtain ⟨rfl,wk⟩ : y = z ∧ fixed k p := cAdj (sym _ _ g) c
  have un : ∀ p j k, paint p = C → fixed j p → fixed k p → paint k = paint j → k = j := by
    intro p j k
    cases p <;> cases j <;> cases k <;> simp [paint,fixed]
  exact Prod.ext rfl (un p j k c f wk (bk.trans eq.symm))

theorem limits {x : Node V} (pt : Positive t) (p : core col (net G) t x) :
    t = low ∨ t = high := by
  obtain ⟨S,m,h⟩ := p
  obtain ⟨⟨i,z⟩,u,e⟩ := touches pt h m C
  obtain ⟨j,n,_,a,la⟩ := endpoints pt h u e A (by decide)
  obtain ⟨_,_,_,_,lb⟩ := endpoints pt h u e B (by decide)
  have lc : t C ≤ 2 := by
    have q := h _ n C (show paint j ≠ C by rw [a]; decide)
    cases j <;> simp [paint] at a
    · apply bound (xs:=[(i,Role.u),(i,v)]) q
      rintro ⟨k,p⟩ ⟨_,g,w⟩
      obtain ⟨rfl,f⟩ : i = k ∧ fixed Role.a p := cAdj g w
      cases p <;> simp [col,paint,fixed] at w f ⊢
    · have le : t C ≤ 1 := by
        apply single (i,w) q
        rintro ⟨k,p⟩ ⟨_,g,m⟩
        obtain ⟨rfl,f⟩ : i = k ∧ fixed l p := cAdj g m
        cases p <;> simp [col,paint,fixed] at m f ⊢
      omega
  have pa := pt A
  have pb := pt B
  have pc := pt C
  by_cases q : t C = 1
  · left; funext d; cases d <;> simp [low] <;> omega
  · right; funext d; cases d <;> simp [high] <;> omega

theorem pos : Positive high := by intro c; cases c <;> decide

section Projection
variable {S : Node V → Prop} (h : Good col (net G) high S)
include h

theorem noAux (i : V) (j : Role) (n : j = l ∨ j = r) : ¬S (i,j) := by
  intro m
  have q : paint j ≠ C := by rcases n with rfl|rfl <;> decide
  have le : high C ≤ 1 := by
    apply single (i,w) (h _ m C q)
    rintro ⟨k,g⟩ ⟨_,e,d⟩
    obtain ⟨rfl,f⟩ : i = k ∧ fixed j g := cAdj e d
    rcases n with rfl|rfl <;> cases g <;> simp [col,paint,fixed] at f d ⊢
  exact (by decide : ¬high C ≤ 1) le

theorem pair {i : V} {p : Role} (m : S (i,p)) : S (i,a) ∧ S (i,b) := by
  obtain ⟨j,s,c⟩ : ∃ j, S (i,j) ∧ paint j = C := by
    by_cases eq : paint p = C
    · exact ⟨p,m,eq⟩
    obtain ⟨⟨z,j⟩,u,e,d⟩ := get (pos C) (h _ m C eq)
    obtain ⟨rfl,_⟩ : i = z ∧ fixed p j := cAdj e d
    exact ⟨j,u,d⟩
  obtain ⟨z,f,g,k,_⟩ := endpoints pos h s c A (by decide)
  obtain ⟨y,bm,_,d,_⟩ := endpoints pos h s c B (by decide)
  have za : z = a := by
    have n := noAux h i z
    cases z <;> simp [paint] at k n ⊢ <;> contradiction
  have yb : y = b := by
    have n := noAux h i y
    cases y <;> simp [paint] at d n ⊢ <;> contradiction
  exact ⟨za ▸ f,yb ▸ bm⟩

theorem closed : Closed G (fun i => S (i,a)) := by
  intro i m
  obtain ⟨⟨j,y⟩,s,g,d⟩ := get (pos B) (h _ m B (by simp [col,paint]))
  obtain ⟨⟨k,z⟩,q,f,p⟩ := get (pos A) (h _ (pair h m).2 A (by simp [col,paint]))
  refine ⟨⟨j,(pair h s).1,?_⟩,⟨k,(pair h q).1,?_⟩⟩
  · have n := noAux h j y
    cases y <;> simp [col,paint,net,fixed] at d g n <;> first | assumption | contradiction
  · have n := noAux h k z
    cases z <;> simp [col,paint,net,fixed] at p f n <;> first | assumption | contradiction
end Projection

def live (p : Role) := p = a ∨ p = b ∨ p = u ∨ p = v
theorem expand {U : V → Prop} (cl : Closed G U) :
    Good col (net G) high (fun x => U x.1 ∧ live x.2) := by
  rintro ⟨i,p⟩ ⟨m,q⟩ c d
  obtain ⟨⟨j,s,e⟩,⟨k,n,f⟩⟩ := cl i m
  have two (z : Role) (ok : z = a ∨ z = b) :
      Many (high C) (fun y => (U y.1 ∧ live y.2) ∧ net G (i,z) y ∧ col y = C) := by
    refine ⟨fun x => (i,if x.val = 0 then u else v),?_,?_⟩
    · intro x; dsimp only; split <;> rcases ok with rfl|rfl <;>
        simp [live,col,paint,net,fixed,show U i from m]
    · intro x y; dsimp only; split <;> split <;> simp [high] at * <;> omega
  rcases (show live p from q) with rfl|rfl|rfl|rfl <;> cases c <;> simp [col,paint] at d
  · exact one (v:=(j,b)) ⟨⟨s,.inr (.inl rfl)⟩,.inr (.inl ⟨rfl,rfl,e⟩),rfl⟩
  · exact two a (.inl rfl)
  · exact one (v:=(k,a)) ⟨⟨n,.inl rfl⟩,.inr (.inr ⟨rfl,rfl,f⟩),rfl⟩
  · exact two b (.inr rfl)
  all_goals first
    | exact one (v:=(i,a)) ⟨⟨m,.inl rfl⟩,.inl ⟨rfl,trivial⟩,rfl⟩
    | exact one (v:=(i,b)) ⟨⟨m,.inr (.inl rfl)⟩,.inl ⟨rfl,trivial⟩,rfl⟩

theorem query (G : Dig V) (i : V) : core col (net G) high (i,a) ↔ Active G i := by
  constructor
  · rintro ⟨S,m,h⟩
    exact ⟨_,m,closed h⟩
  · rintro ⟨U,m,h⟩
    exact ⟨_,⟨m,.inl rfl⟩,expand h⟩

theorem quiet (off : ∀ i, ¬Active G i) (pt : Positive t) (x : Node V) :
    core col (net G) t x ↔ t = low := by
  constructor
  · intro m
    rcases limits pt m with e|rfl
    · exact e
    obtain ⟨S,p,h⟩ := m
    exact (off x.1 ⟨_,(pair h p).1,closed h⟩).elim
  · rintro rfl
    exact allLow _ _

theorem edit (G : Dig V) (s z : V) (x y : Node V) :
    net (back G s z) x y ↔ net G x y ∨ (x = (z,a) ∧ y = (s,b)) ∨
      (y = (z,a) ∧ x = (s,b)) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,o⟩
  cases j <;> cases o <;> simp [net,fixed,back] <;> grind
end PartCore
