import TilePeel

/- Residual demands one cycle and one flow. A pair of different colors always
   contributes two distinct motifs on an oriented graph. -/
namespace TilePeel
open SilentCore
variable {V E F : Type} {I : F → E → Prop} {A : Dig V} {own : F → V}
variable {col : F → Bool} {P : E → Prop} {B : Inventory I}

def Mixed (B : Inventory I) (P : E → Prop) (col : F → Bool)
    (base need : Bool → Nat) (X : E → Prop) :=
  ∀ e, X e → P e ∧ ∀ c, need c ≤ base c + (B.cells X e).countP (fun a => col a == c)
def InMixed (B : Inventory I) (P : E → Prop) (col : F → Bool)
    (base need : Bool → Nat) (e : E) := ∃ X, X e ∧ Mixed B P col base need X
def plus (base : Bool → Nat) (c : Bool) := base c + 1
structure Painted (A : Dig V) (I : F → E → Prop) (own : F → V)
    (col : F → Bool) : Prop extends Tiles A I own where
  other : ∀ a e, I a e →
    (∃ b, I b e ∧ col b ≠ col a ∧ own b = own a) ∨
    (∀ j, A (own a) j → ∃ b, I b e ∧ col b ≠ col a ∧ own b = j)

theorem paint_iff {base : Bool → Nat} {X : E → Prop} :
    Mixed B P col base (plus base) X ↔
    ∀ e, X e → P e ∧ ∀ c, ∃ a, I a e ∧ Full I X a ∧ col a = c := by
  simp only [Mixed,plus,Nat.add_le_add_iff_left]
  constructor
  · intro g e h
    refine ⟨(g e h).1,fun c => ?_⟩
    obtain ⟨a,m,w⟩ := List.countP_pos_iff.mp ((g e h).2 c)
    exact ⟨a,((B.mem _ _ _).mp m).1,((B.mem _ _ _).mp m).2,beq_iff_eq.mp w⟩
  · intro g e h
    refine ⟨(g e h).1,fun c => ?_⟩
    obtain ⟨a,m,w,p⟩ := (g e h).2 c
    exact List.countP_pos_iff.mpr ⟨a,(B.mem _ _ _).mpr ⟨m,w⟩,beq_iff_eq.mpr p⟩

theorem erase {base : Bool → Nat} {X : E → Prop}
    (st : Mixed B P col base (plus base) X) : Feasible B P 0 2 X := by
  intro e h
  obtain ⟨p,g⟩ := paint_iff.mp st e h
  obtain ⟨a,m,w,t⟩ := g true
  obtain ⟨b,n,y,f⟩ := g false
  refine ⟨p,?_⟩
  rw [Nat.zero_add]
  exact (pair (B.unique X e)).mpr ⟨a,b,(B.mem _ _ _).mpr ⟨m,w⟩,
    (B.mem _ _ _).mpr ⟨n,y⟩,fun eq => by subst b; simp [t] at f⟩

theorem paint (t : Painted A I own col) {U : V → Prop} (h : Runs (actual A I own P) U)
    (B : Inventory I) (base : Bool → Nat) :
    Mixed B P col base (plus base) (fun e => ∃ a, I a e ∧ U (own a)) := by
  apply paint_iff.mpr
  rintro e ⟨a,m,u⟩
  obtain ⟨j,v,aw,arc⟩ := h _ u
  refine ⟨aw a rfl e m,fun c => ?_⟩
  by_cases yes : col a = c
  · exact ⟨a,m,fun f l => ⟨a,l,u⟩,yes⟩
  have alt : ∃ b, I b e ∧ col b ≠ col a ∧ U (own b) := by
    rcases t.other a e m with ⟨b,n,d,g⟩|out
    · exact ⟨b,n,d,g.symm ▸ u⟩
    obtain ⟨b,n,d,g⟩ := out j arc
    exact ⟨b,n,d,g.symm ▸ v⟩
  obtain ⟨b,n,d,w⟩ := alt
  refine ⟨b,n,fun f l => ⟨b,l,w⟩,?_⟩
  cases ca : col a <;> cases cb : col b <;> cases c <;> simp_all

theorem directed (t : Painted A I own col) (B : Inventory I) (P : E → Prop)
    (base : Bool → Nat) {e : E} {i : V} (m : Mark I own e i) :
    InMixed B P col base (plus base) e ↔ Live (actual A I own P) i := by
  constructor
  · rintro ⟨X,x,s⟩
    exact (transfer t.toTiles B P 0 m).mp ⟨X,x,erase s⟩
  · rintro ⟨U,u,g⟩
    obtain ⟨a,n⟩ := m.1
    exact ⟨_,⟨a,n,(m.2 a n).symm ▸ u⟩,paint t g B base⟩

theorem mixedSilent (t : Painted A I own col) (B : Inventory I) (P : E → Prop)
    (base : Bool → Nat) {k : V → Nat} {N : Nat}
    (h : Ordered (actual A I own P) k) (b : ∀ i, k i < N) :
    ∀ e, ¬InMixed B P col base (plus base) e := by
  rintro e ⟨X,x,s⟩
  obtain ⟨a,_,l⟩ := extract t.toTiles (e:=e) (B:=B) (r:=0) (P:=P) ⟨X,x,erase s⟩
  exact dead h b _ l

theorem mixedQuery (t : Painted A I own col) (B : Inventory I) (P : E → Prop)
    (base : Bool → Nat) {D : Dig V} {k : V → Nat} {N : Nat} {e : E} {s z : V}
    (m : Mark I own e s) (h : Ordered D k) (b : ∀ i, k i < N)
    (q : actual A I own P = back D s z) :
    InMixed B P col base (plus base) e ↔ Path D s z := by
  rw [directed t B P base m, ← transfer t.toTiles B P 0 m]
  exact (query t.toTiles B P 0 m h b q).1

-- With just one required color, any complete witness certifies all its own edges.
theorem single (B : Inventory I) (P : E → Prop) (col : F → Bool) (c : Bool) (e : E) :
    InMixed B P col (fun _ => 0) (fun d => if d = c then 1 else 0) e ↔
    ∃ a, I a e ∧ Full I P a ∧ col a = c := by
  constructor
  · rintro ⟨X,x,h⟩
    have u := (h _ x).2 c
    simp only [if_pos rfl,Nat.zero_add] at u
    obtain ⟨a,m,w⟩ := List.countP_pos_iff.mp u
    obtain ⟨n,g⟩ := (B.mem _ _ _).mp m
    exact ⟨a,n,fun f y => (h f (g f y)).1,beq_iff_eq.mp w⟩
  · rintro ⟨a,n,g,y⟩
    refine ⟨I a,n,fun f l => ⟨g _ l,fun d => ?_⟩⟩
    dsimp only
    split
    · next eq =>
      subst d
      rw [Nat.zero_add]
      exact List.countP_pos_iff.mpr ⟨a,(B.mem _ _ _).mpr ⟨l,fun _ z => z⟩,beq_iff_eq.mpr y⟩
    · exact Nat.zero_le _

theorem regimes (c f : Nat) : c+f ≤ 1 ∨ (∃ r, c = r+2 ∧ f = 0) ∨
    (∃ r, c = 0 ∧ f = r+2) ∨ (∃ a b, c = a+1 ∧ f = b+1) := by
  by_cases h : c+f ≤ 1
  · exact .inl h
  by_cases u : f = 0
  · exact .inr (.inl ⟨c-2,by omega,u⟩)
  by_cases v : c = 0
  · exact .inr (.inr (.inl ⟨f-2,v,by omega⟩))
  exact .inr (.inr (.inr ⟨c-1,f-1,by omega,by omega⟩))
end TilePeel
