import Maximal
namespace Layers
variable {V : Type}

def core (L : List V) (G : Rel V) (k : Nat) (X : V → Bool) (x : V) :=
  X x && decide (k ≤ L.countP (fun y => G x y && X y))

-- Incidence graph: left state on vertices, right state on potential edges.
-- A present right node survives precisely when BOTH endpoints survived.
abbrev PairState (V : Type) := (V → Bool) × Rel V
def incidence (L : List V) (G : Rel V) (k : Nat) (s : PairState V) : PairState V :=
  (fun x => s.1 x && decide (k ≤ L.countP (s.2 x)),
   fun x y => s.2 x y && G x y && s.1 x && s.1 y)

def completions (G : Rel V) (X : V → Bool) : Rel V :=
  fun x y => G x y && X x && X y

theorem incStep (L : List V) (G : Rel V) (k : Nat) (X : V → Bool) :
    incidence L G k (X,completions G X) =
    (core L G k X,completions G X) := by
  apply Prod.ext
  · funext x
    have eq : completions G X x = fun y => G x y && X x && X y := rfl
    cases h : X x <;> simp [incidence,core,eq,h]
  · funext x y
    simp [incidence,completions,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem incStep2 (L : List V) (G : Rel V) (k : Nat) (X : V → Bool) :
    incidence L G k (core L G k X,completions G X) =
    (core L G k X,completions G (core L G k X)) := by
  apply Prod.ext
  · funext x
    have eq : completions G X x = fun y => G x y && X x && X y := rfl
    cases h : X x <;> simp [incidence,core,eq,h]
  · funext x y
    simp [incidence,completions,core,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem twoRounds (L : List V) (G : Rel V) (k r : Nat) :
    rounds (incidence L G k) ((fun _ => true),G) (2*r) =
    let X := rounds (core L G k) (fun _ => true) r
    (X,completions G X) := by
  induction r with
  | zero =>
    simp [rounds]; funext x y; simp [completions]
  | succ r ih =>
    rw [Nat.mul_succ,rounds,rounds,ih]
    simp only [incStep,incStep2,rounds]

-- D-core is a *paired* bipartite core. The left copy is the tail.
def dc (L : List V) (D : Rel V) (a b : Nat) (X : V → Bool) (x : V) :=
  core L D b X x && core L (fun i j => D j i) a X x
def bic (L : List V) (D : Rel V) (b a : Nat)
    (s : (V → Bool) × (V → Bool)) :=
  (fun x => s.1 x && decide (b ≤ L.countP (fun y => D x y && s.2 y)),
   fun y => s.2 y && decide (a ≤ L.countP (fun x => D x y && s.1 x)))
def dup (X : V → Bool) := (X,X)
def sync (s : (V → Bool) × (V → Bool)) := dup (fun x => s.1 x && s.2 x)

theorem coupled (L : List V) (D : Rel V) (a b r : Nat) (X : V → Bool) :
    rounds (fun s => sync (bic L D b a s)) (dup X) r =
    dup (rounds (dc L D a b) X r) :=
  (transport _ _ dup (fun _ => True) X trivial
    (fun _ _ => trivial) (fun _ _ => rfl) r).2

-- Counterexample: one arc 0 -> 1 survives independent (1,1) but not paired.
def oneArc (x y : Bool) := !x && y
theorem splitFails :
    bic [false,true] oneArc 1 1 (dup (fun _ => true)) = (Bool.not,id) ∧
    bic [false,true] oneArc 1 1 (Bool.not,id) = (Bool.not,id) ∧
    dc [false,true] oneArc 1 1 (fun _ => true) = (fun _ => false) := by
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext <;> funext x <;> cases x <;> rfl
  · apply Prod.ext <;> funext x <;> cases x <;> rfl
  · funext x; cases x <;> rfl

#print axioms twoRounds
#print axioms coupled
#print axioms splitFails
end Layers
