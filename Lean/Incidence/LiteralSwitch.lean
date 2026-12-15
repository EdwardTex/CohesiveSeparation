import Keyed

namespace LiteralSwitch
open Keyed DeltaFamily
variable {A I K W J : Type}

def span (b i : Bool) : Nat :=
  let x := if b then 6 else 0
  let y := if i then 4 else 2
  max x (max 3 y) - min x (min 3 y)

theorem timing (b i : Bool) : span b i = if b = i then 3 else 4 := by
  cases b <;> cases i <;> decide

theorem sign (b i : Bool) : (b ^^ i ^^ false) = false ↔ b = i := by
  cases b <;> cases i <;> decide

open Classical in
noncomputable def credit (p : Prop) := if p then 1 else 0

theorem spoke (k : Nat) (h : 2 ≤ k) (row pivot : Prop) (b i : Bool) :
    k ≤ k-2 + credit row + credit (pivot ∧ b = i) ↔ row ∧ pivot ∧ b = i := by
  unfold credit
  by_cases p : row <;> by_cases q : pivot ∧ b = i <;> simp [p,q] <;> omega

theorem pivot (k : Nat) (h : 2 ≤ k) (S : Bool → Prop) (b : Bool) :
    k ≤ k-1 + credit (S b) ↔ S b := by
  unfold credit
  split <;> simp_all <;> omega

/-- L lists the active literal ports. Read is monotone in the set of
    available literals. Both polarities of a record may occur in rules. -/
abbrev Ports (J : Type) := J → Bool → Prop
def select (b : J → Bool) : Ports J := fun j i => b j = i

variable (read : Ports J → Graph A I K W) (goal : A)
def accepts (b : J → Bool) := live (read (select b)) goal

structure State (A J : Type) where
  root : Prop
  obj : SetOf A
  port : Ports J
  wire : J → Prop

def legal (b : J → Bool) (s : State A J) :=
  (s.root → s.obj goal) ∧
  (∀ x, s.obj x → s.root ∧ step (read s.port) s.obj x) ∧
  (∀ j i, s.port j i → s.root ∧ s.wire j ∧ b j = i) ∧
  (∀ j, s.wire j → s.port j (b j))

def out (b : J → Bool) : State A J :=
  ⟨accepts read goal b,fun x => accepts read goal b ∧ live (read (select b)) x,
   fun j i => accepts read goal b ∧ b j = i,fun _ => accepts read goal b⟩

theorem expand (b : J → Bool) : legal read goal b (out read goal b) := by
  refine ⟨fun h => ⟨h,h⟩,?_,fun _ _ p => ⟨p.1,p.1,p.2⟩,fun _ h => ⟨h,rfl⟩⟩
  intro x p
  refine ⟨p.1,?_⟩
  have e : (out read goal b).port = select b :=
    funext fun j => funext fun i => propext ⟨fun q => q.2,fun q => ⟨p.1,q⟩⟩
  rw [e]
  exact mono _ (fun _ h => ⟨p.1,h⟩) _ (greatest x p.2)

def increasing := ∀ L M, (∀ j i, L j i → M j i) →
  ∀ S, sub (step (read L) S) (step (read M) S)

theorem project (inc : increasing read) {b : J → Bool} {s : State A J}
    (h : legal read goal b s) :
    (s.root → (out read goal b).root) ∧ sub s.obj (out read goal b).obj ∧
    (∀ j i, s.port j i → (out read goal b).port j i) ∧ sub s.wire (out read goal b).wire := by
  have l : sub s.obj (live (read (select b))) := fun _ p =>
    ⟨s.obj,fun x q => inc _ _ (fun _ _ t => (h.2.2.1 _ _ t).2.2) _ x (h.2.1 x q).2,p⟩
  have r : s.root → accepts read goal b := fun p => l _ (h.1 p)
  exact ⟨r,fun _ p => ⟨r (h.2.1 _ p).1,l _ p⟩,
    fun _ _ p => ⟨r (h.2.2.1 _ _ p).1,(h.2.2.1 _ _ p).2.2⟩,
    fun _ p => r (h.2.2.1 _ _ (h.2.2.2 _ p)).1⟩

/-- Even true-to-true toggles change a stationary literal. -/
theorem freeze {b c : J → Bool} {j : J} (flip : b j ≠ c j) :
    (out read goal b).port = (out read goal c).port ↔
    ¬accepts read goal b ∧ ¬accepts read goal c := by
  constructor
  · intro e
    constructor
    · intro p
      have t : (out read goal b).port j (b j) := ⟨p,rfl⟩
      rw [e] at t
      exact flip t.2.symm
    intro p
    have t : (out read goal c).port j (c j) := ⟨p,rfl⟩
    rw [← e] at t
    exact flip t.2
  rintro ⟨p,q⟩
  exact funext fun _ => funext fun _ => propext
    ⟨fun t => (p t.1).elim,fun t => (q t.1).elim⟩
end LiteralSwitch
