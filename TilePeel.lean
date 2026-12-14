import SilentCore

/- Finite local motif inventories. A tile is a set of motifs tied by
   degree-two incidences. No bound on the number of tiles or the threshold. -/
namespace TilePeel
open SilentCore
variable {V E F : Type}

def Full (I : F → E → Prop) (X : E → Prop) (f : F) := ∀ e, I f e → X e
structure Inventory (I : F → E → Prop) where
  cells : (E → Prop) → E → List F
  unique : ∀ X e, (cells X e).Nodup
  mem : ∀ X e a, a ∈ cells X e ↔ I a e ∧ Full I X a

variable {I : F → E → Prop}
def Feasible (B : Inventory I) (P : E → Prop) (r q : Nat) (X : E → Prop) :=
  ∀ e, X e → P e ∧ q ≤ r + (B.cells X e).length
def Member (B : Inventory I) (P : E → Prop) (r q : Nat) (e : E) :=
  ∃ X, X e ∧ Feasible B P r q X

theorem pair {L : List F} (h : L.Nodup) :
    2 ≤ L.length ↔ ∃ a b, a ∈ L ∧ b ∈ L ∧ a ≠ b := by
  match L with
  | [] => simp
  | [a] => simp
  | a::b::l =>
    constructor
    · intro _
      exact ⟨a,b,by simp,by simp,fun d => (List.nodup_cons.mp h).1 (by simp [d])⟩
    · simp

def Tie (I : F → E → Prop) (a b : F) :=
  ∃ e, I a e ∧ I b e ∧ ∀ c, I c e → c ≠ a → c = b

structure Tiles (A : Dig V) (I : F → E → Prop) (own : F → V) : Prop where
  connected : ∀ a b, own a = own b → Path (Tie I) a b
  guard : ∀ i, ∃ a e, own a = i ∧ I a e ∧ ∀ b, I b e → b ≠ a → A i (own b)
  supply : ∀ a e, I a e →
    (∃ b, I b e ∧ b ≠ a ∧ own b = own a) ∨
    (∀ j, A (own a) j → ∃ b, I b e ∧ b ≠ a ∧ own b = j)

variable {A : Dig V} {own : F → V} {P : E → Prop} {r : Nat} {B : Inventory I}
def Awake (I : F → E → Prop) (own : F → V) (P : E → Prop) (i : V) :=
  ∀ a, own a = i → Full I P a
def actual (A : Dig V) (I : F → E → Prop) (own : F → V) (P : E → Prop) : Dig V :=
  fun i j => Awake I own P i ∧ A i j
def Runs (D : Dig V) (U : V → Prop) := ∀ i, U i → ∃ j, U j ∧ D i j
def Live (D : Dig V) (i : V) := ∃ U, U i ∧ Runs D U
def Mark (I : F → E → Prop) (own : F → V) (e : E) (i : V) :=
  (∃ a, I a e) ∧ ∀ a, I a e → own a = i

theorem sibling {X : E → Prop} (s : Feasible B P r (r+2) X) {a : F} {e : E}
    (p : Full I X a) (m : I a e) : ∃ b, I b e ∧ b ≠ a ∧ Full I X b := by
  have u := (s e (p e m)).2
  obtain ⟨x,y,h,k,d⟩ := (pair (B.unique X e)).mp (by omega)
  obtain ⟨v,w⟩ := (B.mem X e x).mp h
  obtain ⟨z,t⟩ := (B.mem X e y).mp k
  by_cases eq : x = a
  · subst x; exact ⟨y,z,Ne.symm d,t⟩
  · exact ⟨x,v,eq,w⟩

theorem spread {X : E → Prop} (s : Feasible B P r (r+2) X) {a b : F}
    (p : Full I X a) (path : Path (Tie I) a b) : Full I X b := by
  induction path with
  | refl => exact p
  | step _ link prev =>
    obtain ⟨e,m,_,force⟩ := link
    obtain ⟨x,g,d,f⟩ := sibling s prev m
    exact force x g d ▸ f

theorem project (t : Tiles A I own) {X : E → Prop} (s : Feasible B P r (r+2) X) :
    Runs (actual A I own P) (fun i => ∃ a, own a = i ∧ Full I X a) := by
  rintro i ⟨a,p,m⟩
  have all : ∀ b, own b = i → Full I X b :=
    fun b q => spread s m (t.connected _ _ (p.trans q.symm))
  obtain ⟨b,e,h,y,gate⟩ := t.guard i
  obtain ⟨c,z,d,f⟩ := sibling s (all b h) y
  exact ⟨own c,⟨c,rfl,f⟩,fun u g v l => (s v (all u g v l)).1,gate c z d⟩

theorem extract (t : Tiles A I own) {e : E} (h : Member B P r (r+2) e) :
    ∃ a, I a e ∧ Live (actual A I own P) (own a) := by
  obtain ⟨X,x,s⟩ := h
  have u := (s _ x).2
  obtain ⟨a,_,ha,_⟩ := (pair (B.unique X e)).mp (by omega)
  obtain ⟨m,g⟩ := (B.mem X e a).mp ha
  exact ⟨a,m,_,⟨a,rfl,g⟩,project t s⟩

theorem grow (t : Tiles A I own) {U : V → Prop} (h : Runs (actual A I own P) U)
    (B : Inventory I) (r : Nat) :
    Feasible B P r (r+2) (fun e => ∃ a, I a e ∧ U (own a)) := by
  let X := fun e => ∃ a, I a e ∧ U (own a)
  rintro e ⟨a,m,u⟩
  obtain ⟨j,v,aw,arc⟩ := h _ u
  refine ⟨aw a rfl e m,?_⟩
  have alt : ∃ b, I b e ∧ b ≠ a ∧ U (own b) := by
    rcases t.supply a e m with ⟨b,n,d,g⟩|out
    · exact ⟨b,n,d,g.symm ▸ u⟩
    obtain ⟨b,n,d,g⟩ := out j arc
    exact ⟨b,n,d,g.symm ▸ v⟩
  obtain ⟨b,n,d,w⟩ := alt
  have both : 2 ≤ (B.cells X e).length := by
    apply (pair (B.unique X e)).mpr
    exact ⟨b,a,(B.mem _ _ _).mpr ⟨n,fun f k => ⟨b,k,w⟩⟩,
      (B.mem _ _ _).mpr ⟨m,fun f k => ⟨a,k,u⟩⟩,d⟩
  exact Nat.add_le_add_left both r

theorem transfer (t : Tiles A I own) (B : Inventory I) (P : E → Prop) (r : Nat)
    {e : E} {i : V} (m : Mark I own e i) :
    Member B P r (r+2) e ↔ Live (actual A I own P) i := by
  constructor
  · intro h
    obtain ⟨a,n,l⟩ := extract t h
    exact m.2 _ n ▸ l
  · rintro ⟨U,u,g⟩
    obtain ⟨a,n⟩ := m.1
    exact ⟨_,⟨a,n,(m.2 a n).symm ▸ u⟩,grow t g B r⟩

theorem dead {D : Dig V} {k : V → Nat} {N : Nat} (h : Ordered D k)
    (b : ∀ i, k i < N) : ∀ i, ¬ Live D i := by
  rintro i ⟨U,m,g⟩
  induction i using (measure (fun j => N - k j)).wf.induction with
  | h i ih =>
    obtain ⟨j,v,d⟩ := g i m
    have u := h i j d
    have w := b i
    exact ih j (show N - k j < N - k i by omega) v

theorem query (t : Tiles A I own) (B : Inventory I) (P : E → Prop) (r : Nat)
    {D : Dig V} {k : V → Nat} {N : Nat} {e : E} {s z : V}
    (m : Mark I own e s) (h : Ordered D k) (b : ∀ i, k i < N)
    (q : actual A I own P = back D s z) :
    (Member B P r (r+2) e ↔ Path D s z) ∧
    (¬Path D s z → ∀ f, ¬Member B P r (r+2) f) := by
  classical
  have neg : ¬Path D s z → ∀ f, ¬Member B P r (r+2) f := by
    intro no f p
    obtain ⟨a,_,l⟩ := extract t p
    rw [q] at l
    let k' := fun i => if Path D s i then N + k i else k i
    have ord : Ordered (back D s z) k' := by
      unfold k'
      rintro i j (d|⟨rfl,rfl⟩)
      · have u := h i j d
        by_cases y : Path D s i
        · simp [y,Path.step y d,u]
        · simp only [if_neg y]; split <;> omega
      · simp [no,Path.refl]; have := b i; omega
    have bound : ∀ i, k' i < N + N := by
      intro i; have := b i; unfold k'; split <;> omega
    exact dead ord bound _ l
  refine ⟨⟨fun p => Classical.byContradiction fun no => neg no e p,?_⟩,neg⟩
  intro yes
  rw [transfer t B P r m,q]
  obtain ⟨U,p,g⟩ := positive yes
  exact ⟨U,p,fun i u => (g i u).1⟩

theorem low (B : Inventory I) {e : E} (P : E → Prop) (r : Nat) :
    Member B P r (r+1) e ↔ ∃ a, I a e ∧ Full I P a := by
  constructor
  · rintro ⟨X,p,h⟩
    have u := (h _ p).2
    have pos : 1 ≤ (B.cells X e).length := by omega
    obtain ⟨a,m⟩ : ∃ a, a ∈ B.cells X e := by
      cases g : B.cells X e with
      | nil => simp [g] at pos
      | cons a l => exact ⟨a,by simp [g]⟩
    obtain ⟨d,f⟩ := (B.mem _ _ _).mp m
    exact ⟨a,d,fun i n => (h _ (f _ n)).1⟩
  · rintro ⟨a,d,f⟩
    refine ⟨I a,d,fun i n => ⟨f _ n,?_⟩⟩
    have p : a ∈ B.cells (I a) i := (B.mem _ _ _).mpr ⟨n,fun _ g => g⟩
    cases g : B.cells (I a) i with
    | nil => simp [g] at p
    | cons x l => simp

theorem silent (t : Tiles A I own) (B : Inventory I) (P : E → Prop) (r : Nat)
    {k : V → Nat} {N : Nat} (h : Ordered (actual A I own P) k) (b : ∀ i, k i < N)
    (covered : ∀ e, P e → ∃ a, I a e ∧ Full I P a) {e : E} (p : P e) (q : Nat) :
    Member B P r q e ↔ q ≤ r+1 := by
  constructor
  · rintro ⟨X,x,g⟩
    apply Classical.byContradiction
    intro ne
    have big : Member B P r (r+2) e :=
      ⟨X,x,fun f m => ⟨(g _ m).1,by have := (g _ m).2; omega⟩⟩
    obtain ⟨a,_,l⟩ := extract t big
    exact dead h b _ l
  · intro u
    obtain ⟨X,x,g⟩ := (low B P r).mpr (covered _ p)
    exact ⟨X,x,fun f m => ⟨(g _ m).1,Nat.le_trans u (g _ m).2⟩⟩
end TilePeel
