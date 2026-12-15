import TimeOnline
import TileCircuit

/- Three time stamps. Every full triangular flag contains one event of
   each time. The support test on each event counts complete triangles. -/
namespace TimeTiles
open TilePeel SilentCore TimeWire
variable {V E F : Type} {I : F → E → Prop}
structure Clock (I : F → E → Prop) (time : E → Nat) : Prop where
  bound : ∀ e, time e ≤ 2
  span : ∀ f, (∃ x, I f x ∧ time x = 0) ∧ (∃ y, I f y ∧ time y = 2)
  unique : ∀ f x y, I f x → I f y → time x = time y → x = y

def short (I : F → E → Prop) (time : E → Nat) (d : Nat) (f : F) :=
  ∀ x y, I f x → I f y → close d (time x) (time y)

variable {time : E → Nat} {P : E → Prop}
theorem spanIff (h : Clock I time) (d : Nat) (f : F) : short I time d f ↔ 2 ≤ d := by
  constructor
  · intro s
    obtain ⟨⟨x,a,u⟩,y,b,v⟩ := h.span f
    have := (s x y a b).2
    omega
  · intro b x y _ _
    have := h.bound x; have := h.bound y; unfold close; omega

open scoped Classical
noncomputable def support (B : Inventory I) (time : E → Nat) (d : Nat)
    (X : E → Prop) (e : E) :=
  ((B.cells X e).filter (fun f => decide (short I time d f))).length

def survives (B : Inventory I) (time : E → Nat) (P : E → Prop) (d k : Nat) (e : E) :=
  ∃ X : E → Prop, X e ∧ ∀ y, X y → P y ∧ k ≤ support B time d X y

theorem decode (h : Clock I time) (B : Inventory I) (d k : Nat) (e : E) :
    survives B time P d k e ↔ (if 2 ≤ d then Member B P 0 k e else P e ∧ k = 0) := by
  unfold survives Member Feasible support
  split
  · rename_i a
    have tt : ∀ L : List F, (L.filter fun _ => true) = L := by intro L; induction L <;> simp_all
    simp [spanIff h,a,tt]
  · rename_i a
    have tt : ∀ L : List F, (L.filter fun _ => false) = [] := by intro L; induction L <;> simp_all
    simp [spanIff h,a,tt]
    constructor
    · rintro ⟨X,m,t⟩
      exact t _ m
    · rintro ⟨m,rfl⟩
      exact ⟨P,m,by simp⟩

theorem evaluate {G : Type} {D : TileCircuit.Circuit V G} {own : F → V} {T : V → Prop}
    {i : V} {e : E} (h : Clock I time) (B : Inventory I)
    (w : TileCircuit.Wiring D I own (fun a b => a ≠ b))
    (ev : TileCircuit.Eval D T) (m : Mark I own e i) :
    survives B time (fun _ => True) 2 2 e ↔ T i := by
  rw [decode h,if_pos (Nat.le_refl _)]
  exact TileCircuit.scalar w ev B m 0

/- Replace each candidate arc by an intermediate site with its own key. -/
open Online TimeWire.OnlineHost
variable {d : Nat}
abbrev Node (M : Matrix d) := Sum (Site d) (ArcName M)
def step (M : Matrix d) : Dig (Node M)
  | .inl i, .inr a => i = a.val.1
  | .inr a, .inl j => j = a.val.2
  | _, _ => False
def enabled (M : Matrix d) (u v : Vec d) (p : Nat) : Node M → Prop
  | .inl _ => True
  | .inr a => on M u v p a

variable {M : Matrix d} {u v : Vec d} {p : Nat} {own : F → Node M}
structure Host (M : Matrix d) (I : F → E → Prop) (own : F → Node M)
    (time : E → Nat) (P : E → Prop) (u v : Vec d) (p : Nat) : Prop where
  tiles : Tiles (step M) I own
  colors : Clock I time
  switch : ∀ x, Awake I own P x ↔ enabled M u v p x
  covered : ∀ e, P e → ∃ f, I f e ∧ Full I P f

theorem project (h : Host M I own time P u v p) {S : Node M → Prop}
    (g : Runs (actual (step M) I own P) S) :
    Runs (frame M u v p) (fun i => S (.inl i)) := by
  intro i m
  obtain ⟨a,t,_,x⟩ := g (.inl i) m
  cases a with
  | inl j => exact False.elim x
  | inr a =>
    obtain ⟨j,q,l,y⟩ := g (.inr a) t
    cases j with
    | inr _ => exact False.elim y
    | inl j =>
      change i = a.val.1 at x
      change j = a.val.2 at y
      exact ⟨j,q,by rw [x,y]; exact (h.switch _).mp l⟩

theorem expand (h : Host M I own time P u v p) {S : Site d → Prop}
    (g : Runs (frame M u v p) S) :
    ∃ W, Runs (actual (step M) I own P) W ∧ ∀ i, S i → W (.inl i) := by
  let W : Node M → Prop
    | .inl i => S i
    | .inr a => on M u v p a ∧ S a.val.2
  refine ⟨W,?_,fun _ m => m⟩
  rintro (i|a) t
  · obtain ⟨j,n,b⟩ := g i t
    exact ⟨.inr ⟨(i,j),inside _ _ _ _ _ _ b⟩,⟨b,n⟩,(h.switch _).mpr trivial,rfl⟩
  · exact ⟨.inl a.val.2,t.2,(h.switch _).mpr t.1,rfl⟩

theorem noCycle {i : Site d} (a : p ≤ slots d ∨ ¬yes M u v) : ¬Live (frame M u v p) i := by
  unfold frame
  split
  · exact dead order bounded _
  · rename_i late
    have n := a.resolve_left late
    let r := fun j => if Path (Arc M u v) (source d) j then 4*(d+1)+rank j else rank j
    have ord : Ordered (final M u v) r := by
      rintro j l (e|⟨rfl,rfl⟩)
      · have := order _ _ e
        by_cases q : Path (Arc M u v) (source d) j
        · simp [r,q,q.step e,this]
        · simp only [r,if_neg q]; split <;> omega
      · have no : ¬Path (Arc M u v) (source d) (sink d) := fun t => n (Online.query.mp t)
        simp [r,no,Path.refl]; have := bounded (sink d); omega
    exact dead ord (N:=8*(d+1)) (by intro j; unfold r; have := bounded j; split <;> omega) _

theorem profile (h : Host M I own time P u v p) (B : Inventory I)
    (a : p ≤ slots d ∨ ¬yes M u v) (e : E) (b : P e) (D k : Nat) :
    survives B time P D k e ↔ k = 0 ∨ (2 ≤ D ∧ k ≤ 1) := by
  rw [decode h.colors]
  split
  · rename_i l
    constructor
    · rintro ⟨X,t,g⟩
      by_cases small : k ≤ 1
      · exact .inr ⟨l,small⟩
      have m : Member B P 0 2 e := ⟨X,t,fun y z => ⟨(g y z).1,
        Nat.le_trans (by omega : 2 ≤ k) (g y z).2⟩⟩
      obtain ⟨f,_,W,x,c⟩ := extract h.tiles m
      have w := project h c
      cases eq : own f with
      | inl j => exact (noCycle a (i:=j) ⟨_,eq ▸ x,w⟩).elim
      | inr i =>
        obtain ⟨j,n,_,z⟩ := c _ x
        rw [eq] at z
        cases j with
        | inl y => exact (noCycle a (i:=y) ⟨_,n,w⟩).elim
        | inr _ => exact False.elim z
    · intro q
      obtain ⟨X,s,g⟩ := (low B P 0).mpr (h.covered _ b)
      exact ⟨X,s,fun x t => ⟨(g x t).1,Nat.le_trans (by omega : k ≤ 1) (g x t).2⟩⟩
  · rename_i l; simp [b,l]

theorem answer (h : Host M I own time P u v (slots d+1)) (B : Inventory I) {e : E}
    (m : Mark I own e (.inl (source d))) :
    survives B time P 2 2 e ↔ yes M u v := by
  rw [decode h.colors,if_pos (Nat.le_refl _),transfer h.tiles B P 0 m]
  constructor
  · intro l
    apply Classical.byContradiction
    intro no
    obtain ⟨S,s,g⟩ := l
    exact noCycle (.inr no) (i:=source d) (p:=slots d+1) ⟨_,s,project h g⟩
  · intro t
    obtain ⟨S,n,g⟩ := positive (Online.query.mpr t)
    have q : Runs (frame M u v (slots d+1)) S := by
      rw [frame,if_neg (by omega)]
      exact fun i x => (g i x).1
    obtain ⟨W,r,w⟩ := expand h q
    exact ⟨W,w _ n,r⟩
end TimeTiles
