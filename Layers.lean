import Cohesive

/- The product lift uses the same seven colors as the budget construction,
   but here EVERY base edge is copied along the tournament. -/
namespace Layers
open Cohesive
variable {V : Type}
abbrev Rel (V : Type) := V → V → Bool
def Sym (G : Rel V) := ∀ x y, G x y = G y x

def U (G : Rel V) (x y z : V) := G x z && G y z
def Cycle (D : Rel V) (x y z : V) := D y z && D z x
def Flow (D : Rel V) (x y z : V) :=
  (D z x && D z y) || (D x z && D z y) || (D x z && D y z)

def copies (L : List V) := L.flatMap fun x => colors.map (fun i => (x,i))
def lift (G : Rel V) : Rel (V × C) :=
  fun x y => G x.1 y.1 && arc x.2 y.2

theorem oriented (G : Rel V) (x y : V × C) (h : lift G x y = true) :
    lift G y x = false := by
  have h' := (template _ _ (Bool.and_eq_true_iff.mp h).2).1
  simp [lift,h']

theorem countCopies (L : List V) (p : V → Bool) (q : C → Bool) :
    (copies L).countP (fun z => p z.1 && q z.2) = colors.countP q * L.countP p := by
  induction L with
  | nil => simp [copies]
  | cons a L ih =>
    rw [show copies (a :: L) = colors.map (fun i => (a,i)) ++ copies L from rfl,
      List.countP_append, ih, List.countP_map, List.countP_cons, Nat.mul_add]
    cases ha : p a <;> simp [Function.comp_def, ha, Nat.add_comm]

theorem supports {G : Rel V} (hs : Sym G) (L : List V) (x y : V)
    {i j : C} (a : arc i j = true) :
    (copies L).countP (Cycle (lift G) (x,i) (y,j)) = 2 * L.countP (U G x y) ∧
    (copies L).countP (Flow (lift G) (x,i) (y,j)) = 3 * L.countP (U G x y) := by
  constructor
  · rw [← (template i j a).2.1, ← countCopies]
    apply List.countP_congr
    rintro ⟨z,l⟩ _
    simp only [Cycle,lift,U,cyc,hs z x,Bool.and_eq_true]
    simp [and_assoc,and_left_comm,and_comm]
  · rw [← (template i j a).2.2, ← countCopies]
    apply List.countP_congr
    rintro ⟨z,l⟩ _
    simp only [Flow,lift,U,flow,hs z x,hs z y]
    cases G x z <;> cases G y z <;> simp

def need (c f : Nat) := max ((c+1)/2) ((f+2)/3)
theorem ceil_iff (c f t : Nat) :
    (c ≤ 2*t ∧ f ≤ 3*t) ↔ need c f ≤ t := by unfold need; omega

def und (L : List V) (t : Nat) (G : Rel V) : Rel V :=
  fun x y => G x y && decide (t ≤ L.countP (U G x y))
def dir (L : List V) (c f : Nat) (D : Rel V) : Rel V :=
  fun x y => D x y && decide (c ≤ L.countP (Cycle D x y) ∧ f ≤ L.countP (Flow D x y))

theorem symStep {G : Rel V} (hs : Sym G) (L : List V) (t : Nat) :
    Sym (und L t G) := by
  intro x y
  have eq : U G x y = U G y x := by funext z; simp [U,Bool.and_comm]
  simp only [und,hs x y,eq]

theorem commute {G : Rel V} (hs : Sym G) (L : List V) (c f : Nat) :
    dir (copies L) c f (lift G) = lift (und L (need c f) G) := by
  funext ⟨x,i⟩ ⟨y,j⟩
  by_cases a : arc i j = true
  · obtain ⟨h1,h2⟩ := supports hs L x y a
    unfold dir
    simp only [h1,h2,ceil_iff]
    simp [lift,und,a]
  · simp [dir,lift,a]

def rounds {A : Type} (P : A → A) (s : A) : Nat → A
  | 0 => s
  | r+1 => P (rounds P s r)

theorem transport {A B : Type} (P : A → A) (Q : B → B) (F : A → B)
    (I : A → Prop) (init : A) (valid : I init)
    (step : ∀ s, I s → I (P s)) (sim : ∀ s, I s → Q (F s) = F (P s)) (r : Nat) :
    I (rounds P init r) ∧ rounds Q (F init) r = F (rounds P init r) := by
  induction r with
  | zero => exact ⟨valid,rfl⟩
  | succ r ih =>
    simp only [rounds,ih.2]
    exact ⟨step _ ih.1,sim _ ih.1⟩

theorem exactRounds {G : Rel V} (hs : Sym G) (L : List V) (c f r : Nat) :
    rounds (dir (copies L) c f) (lift G) r =
    lift (rounds (und L (need c f)) G r) :=
  (transport _ _ lift Sym G hs (fun _ h => symStep h L (need c f))
    (fun _ h => commute h L c f) r).2

def survives (P : Rel V → Rel V) (G : Rel V) (x y : V) :=
  ∀ r, rounds P G r x y = true

theorem membership {G : Rel V} (hs : Sym G) (L : List V) (x y : V)
    {i j : C} (a : arc i j = true) (c f : Nat) :
    survives (dir (copies L) c f) (lift G) (x,i) (y,j) ↔
    survives (und L (need c f)) G x y := by
  simp only [survives,exactRounds hs,lift,a,Bool.and_true]

theorem profile {G : Rel V} (hs : Sym G) (L : List V) (x y : V)
    {i j : C} (a : arc i j = true) {t : Nat}
    (h : ∀ d, survives (und L d) G x y ↔ d ≤ t) (c f : Nat) :
    survives (dir (copies L) c f) (lift G) (x,i) (y,j) ↔
    c ≤ 2*t ∧ f ≤ 3*t := by
  rw [membership hs L x y a, h, ceil_iff]

#print axioms exactRounds
#print axioms profile
end Layers
