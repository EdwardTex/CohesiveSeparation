import Std

/- One normalized transition either halts or changes control and writes
   at most one word. A no-op can write a reserved scratch word. -/
namespace Rollback
abbrev Heap := Nat → Nat
abbrev Log := List (Nat × Nat)
def put (h : Heap) (a w : Nat) : Heap := fun b => if b = a then w else h b

def undo : Log → Heap → Heap
  | [], h => h
  | (a,w) :: l, h => undo l (put h a w)

theorem restore (h : Heap) (a w : Nat) (l : Log) :
    undo ((a,h a)::l) (put h a w) = undo l h := by
  have e : put (put h a w) a (h a) = h := by
    funext b
    by_cases eq : b = a <;> simp [put,eq]
  rw [undo,e]

inductive Move (C : Type)
  | halt (b : Bool)
  | write (a w : Nat) (next : C)
abbrev Code (C : Type) := Heap → C → Move C
variable {C : Type} {step : Code C}

inductive Halts (step : Code C) : Heap → C → Nat → Bool → Prop
  | done {h c b} : step h c = .halt b → Halts step h c 1 b
  | more {h c a w s n b} : step h c = .write a w s →
      Halts step (put h a w) s n b → Halts step h c (n+1) b

structure Trace where
  answer : Option Bool
  mem : Heap
  log : Log

def run (step : Code C) : Nat → Heap → C → Log → Trace
  | 0, h, _, l => ⟨none,h,l⟩
  | fuel+1, h, c, l =>
    match step h c with
    | .halt b => ⟨some b,h,l⟩
    | .write a w s => run step fuel (put h a w) s ((a,h a)::l)

theorem accounting (step : Code C) (fuel : Nat) (h : Heap) (c : C) (l : Log) :
    let t := run step fuel h c l
    undo t.log t.mem = undo l h ∧ t.log.length ≤ fuel + l.length := by
  induction fuel generalizing h c l with
  | zero => simp [run]
  | succ fuel ih =>
    cases e : step h c with
    | halt b => simp [run,e]
    | write a w s =>
      have t := ih (put h a w) s ((a,h a)::l)
      simpa [run,e,restore,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

theorem outcome {h : Heap} {c : C} {n : Nat} {b : Bool} (p : Halts step h c n b)
    (fuel : Nat) (l : Log) :
    (run step fuel h c l).answer = if n ≤ fuel then some b else none := by
  induction p generalizing fuel l with
  | done e => cases fuel <;> simp [run,e]
  | more e _ ih =>
    cases fuel with
    | zero => simp [run]
    | succ f => simp [run,e,ih]

/-- A timeout returns true. Only false instances need an a priori time bound. -/
def simulate (step : Code C) (fuel : Nat) (h : Heap) (c : C) : Bool × Heap :=
  let t := run step fuel h c []
  (t.answer.getD true,undo t.log t.mem)

theorem cutoff {h : Heap} {c : C} {n fuel : Nat} {b : Bool}
    (p : Halts step h c n b) (fast : b = false → n ≤ fuel) :
    simulate step fuel h c = (b,h) ∧ (run step fuel h c []).log.length ≤ fuel := by
  obtain ⟨a,r⟩ := accounting step fuel h c []
  refine ⟨?_,by simpa using r⟩
  simp only [simulate,outcome p,a,undo]
  cases b
  · simp [fast rfl]
  · split <;> rfl

/- The tail of the input stream is not passed to the current program. -/
def stream (step : Code C) (fuel : Nat) (h : Heap) : List C → List Bool × Heap
  | [] => ([],h)
  | c::cs =>
    let t := simulate step fuel h c
    let s := stream step fuel t.2 cs
    (t.1::s.1,s.2)

theorem online {h : Heap} {fuel : Nat} {X : Type} (init : X → C) (target : X → Bool)
    (p : ∀ x, ∃ n, Halts step h (init x) n (target x) ∧ (target x = false → n ≤ fuel))
    (xs : List X) :
    stream step fuel h (xs.map init) = (xs.map target,h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,r,b⟩ := p x
    simp [stream,(cutoff r b).1,ih]
end Rollback
