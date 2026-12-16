import UniformChange

/- A core with several neighbourhood tests. Removing a known stable
   set subtracts its exact contribution from every local threshold. -/
namespace DemandCycle
open DeltaFamily Cone UniformChange
variable {V I : Type} {A S T : SetOf V} {p n : Nat} {x : V}

theorem minusOne (h : size (p+1) A) (a : A x) : size p (drop A x) := by
  refine ⟨remove h.1 x,fun b => h.2 ?_⟩
  apply BlockTools.mono _ (BlockTools.addOne x b (fun l => l.2 rfl))
  rintro _ (rfl|q)
  · exact a
  exact q.1

theorem discount (h : size p A) (d : ∀ y, A y → ¬ S y) :
    Many (p+n) (union A S) ↔ Many n S := by
  induction p generalizing A with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨BlockTools.mono (fun y a => a.resolve_left (fun m =>
      h.2 ⟨fun _ => y,fun _ => m,fun i j _ => Fin.ext (by omega)⟩)),
      BlockTools.mono (fun _ q => .inr q)⟩
  | succ p ih =>
    obtain ⟨f,t,_⟩ := h.1
    have a := t 0
    have l := ih (minusOne h a) (fun _ q => d _ q.1)
    rw [Nat.succ_add]
    constructor
    · intro b
      apply l.mp
      apply BlockTools.mono _ (remove b (f 0))
      rintro y ⟨m|m,u⟩
      · exact .inl ⟨m,u⟩
      exact .inr m
    intro b
    have no : ¬ union (drop A (f 0)) S (f 0) :=
      fun r => r.elim (fun s => s.2 rfl) (d _ a)
    apply BlockTools.mono _ (BlockTools.addOne _ (l.mpr b) no)
    rintro y (rfl|m|m)
    · exact .inl a
    · exact .inl m.1
    exact .inr m

structure System (V I : Type) where
  edge : V → I → V → Prop
  need : V → I → Nat

def step (G : System V I) (S : SetOf V) (x : V) :=
  ∀ i, Many (G.need x i) (fun y => G.edge x i y ∧ S y)

def live (G : System V I) (x : V) := ∃ S, sub S (step G S) ∧ S x

variable {G : System V I}

theorem mono (s : sub S T) : sub (step G S) (step G T) :=
  fun _ l i => BlockTools.mono (fun _ h => ⟨h.1,s _ h.2⟩) (l i)

theorem greatest : sub (live G) (step G (live G)) := by
  rintro x ⟨S,t,m⟩
  exact mono (fun _ q => ⟨S,t,q⟩) _ (t _ m)

theorem fixed : step G (live G) = live G :=
  antisym (fun _ t => ⟨_,mono greatest,t⟩) greatest

structure Layout (G : System V I) (A : SetOf V) where
  pad : V → I → Nat
  rest : V → I → Nat
  stable : sub A (step G A)
  count : ∀ x, ¬ A x → ∀ i, size (pad x i) (fun y => G.edge x i y ∧ A y)
  budget : ∀ x, ¬ A x → ∀ i, G.need x i = pad x i + rest x i

variable (L : Layout G A)

def residual (G : System V I) (A : SetOf V) (L : Layout G A) : System V I :=
  ⟨fun x i y => G.edge x i y ∧ ¬ A y,L.rest⟩

theorem reduce (z : ¬ A x) :
    step G (union A S) x ↔ step (residual G A L) S x := by
  apply forall_congr'
  intro i
  rw [L.budget x z i]
  have eq : (fun y => G.edge x i y ∧ union A S y) =
      union (fun y => G.edge x i y ∧ A y) (fun y => (G.edge x i y ∧ ¬ A y) ∧ S y) := by
    funext y
    unfold union
    apply propext
    by_cases m : A y <;> simp [m]
  rw [eq]
  exact discount (L.count x z i) (fun _ p q => q.1.2 p.2)

theorem project (z : ¬ A x) : live G x ↔ live (residual G A L) x := by
  constructor
  · intro a
    refine ⟨fun y => live G y ∧ ¬ A y,?_,a,z⟩
    rintro y ⟨b,c⟩
    apply (reduce L c).mp
    apply mono _ y (greatest _ b)
    intro j h
    exact (Classical.em (A j)).imp_right fun n => ⟨h,n⟩
  rintro ⟨S,t,m⟩
  refine ⟨union A S,?_,.inr m⟩
  intro y b
  by_cases a : A y
  · exact mono (fun _ h => .inl h) y (L.stable _ a)
  exact (reduce L a).mpr (t y (b.resolve_left a))

-- Each unconstrained channel uses zero residual budget.
theorem unary {i : I} {y : V} (one : G.need x i = 1)
    (other : ∀ j, j ≠ i → G.need x j = 0)
    (unique : ∀ w, G.edge x i w ↔ w = y) : live G x ↔ live G y := by
  constructor
  · intro a
    have h := greatest x a i
    rw [one] at h
    obtain ⟨f,m,_⟩ := h
    exact (unique _ |>.mp (m 0).1) ▸ (m 0).2
  intro a
  apply (show step G (live G) x → live G x from fun p => ⟨_,mono greatest,p⟩)
  intro j
  by_cases e : j = i
  · subst j
    rw [one]
    exact ⟨fun _ => y,fun _ => ⟨(unique _).mpr rfl,a⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  rw [other _ e]
  exact ⟨Fin.elim0,fun u => u.elim0,fun u => u.elim0⟩

-- A full channel is the AND of all its sources. This includes a
-- switch with B equal sources and one optional incidence.
theorem channel {U : SetOf V} (h : size n U) (e : sub A U) :
    Many n (fun y => A y ∧ S y) ↔ sub U (fun y => A y ∧ S y) := by
  constructor
  · intro t
    have a : sub (fun y => A y ∧ S y) U := fun y p => e _ p.1
    have ht : size n (fun y => A y ∧ S y) :=
      ⟨t,fun l => h.2 (BlockTools.mono a l)⟩
    exact fun y m => (congrFun (rigid ht h a).symm y).mp m
  exact fun b => BlockTools.mono b h.1

theorem switch {U : SetOf V} (h : size n U) (xU : U x)
    (same : ∀ y, U y → (S y ↔ S x)) (on : Prop) :
    Many n (fun y => (U y ∧ (y ≠ x ∨ on)) ∧ S y) ↔ on ∧ S x := by
  rw [channel h (fun _ p => p.1)]
  exact ⟨fun a => ⟨(a x xU).1.2.resolve_left (fun l => l rfl),(a x xU).2⟩,
    fun a y b => ⟨⟨b,.inr a.1⟩,(same y b).mpr a.2⟩⟩

-- All non-anchor bits are zero if every surviving signal would need
-- an earlier surviving signal. Only one deficient demand is needed.
theorem silent (rank : V → Nat)
    (back : ∀ y, ¬ A y → live (residual G A L) y →
      ∃ j, ¬ A j ∧ live (residual G A L) j ∧ rank j < rank y) :
    live G = A := by
  apply antisym _ (fun _ p => ⟨A,L.stable,p⟩)
  have no : ∀ b y, rank y < b → ¬ A y → ¬ live (residual G A L) y := by
    intro b
    induction b with
    | zero => intro y h; omega
    | succ n ih =>
      intro y h a t
      obtain ⟨j,q,l,r⟩ := back y a t
      exact ih j (by omega) q l
  exact fun y t => Classical.byContradiction fun a =>
    no (rank y+1) y (by omega) a ((project L a).mp t)

-- Deleting incidences at x never changes another bit once the
-- remaining peers fill every demand. Equal rows give the lookup.
variable {H : System V I}

def sameRow (G : System V I) (x y : V) :=
  G.need x = G.need y ∧ G.edge x = G.edge y

theorem agree {y : V} (h : sameRow G x y) : live G x ↔ live G y := by
  have k : step G (live G) x ↔ step G (live G) y := by
    unfold step
    rw [h.1,h.2]
  rw [fixed] at k
  exact k

structure Edit (H G : System V I) (x : V) (P : SetOf V) (b : Nat) : Prop where
  need : H.need = G.need
  cap : ∀ u j, G.need u j ≤ b
  up : ∀ u j w, H.edge u j w → G.edge u j w
  clean : ∀ u j w, u ≠ x → w ≠ x → G.edge u j w → H.edge u j w
  many : Many b P
  peer : ∀ w, P w → w ≠ x ∧ sameRow G x w ∧ ∀ u j, G.edge u j x → G.edge u j w

theorem keep {y : V} (u : Edit H G x A n) (m : y ≠ x) : live G y ↔ live H y := by
  constructor
  · intro l
    refine ⟨drop (live G) x,?_,l,m⟩
    rintro v ⟨a,c⟩ i
    rw [u.need]
    by_cases r : G.edge v i x ∧ live G x
    · apply BlockTools.mono _ (BlockTools.weaken (u.cap v i) u.many)
      intro w q
      obtain ⟨d,e,g⟩ := u.peer _ q
      exact ⟨u.clean _ _ _ c d (g _ _ r.1),(agree e).mp r.2,d⟩
    apply BlockTools.mono _ (greatest v a i)
    intro w t
    have d : w ≠ x := fun e => r (e ▸ t)
    exact ⟨u.clean _ _ _ c d t.1,t.2,d⟩
  intro l
  refine ⟨live H,?_,l⟩
  intro v a i
  rw [← u.need]
  exact BlockTools.mono (fun w p => ⟨u.up _ _ _ p.1,p.2⟩) (greatest v a i)

theorem lookup {r : V} (u : Edit H G x A n) (p : A r) : live G x ↔ live H r :=
  (agree (u.peer r p).2.1).trans (keep u (u.peer r p).1)

end DemandCycle
