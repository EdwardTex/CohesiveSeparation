import Simulations
open Layers
namespace SignCover
variable {V : Type}

-- true means a negative edge; a vertex in the cover carries a Boolean label.
def nodes (L : List V) := L.flatMap fun x => [(x,false),(x,true)]
def cover (s G : Rel V) : Rel (V × Bool) :=
  fun x y => G x.1 y.1 && (y.2 == (x.2 ^^ s x.1 y.1))
def dup (X : V → Bool) : V × Bool → Bool := fun x => X x.1
def balanced (s G : Rel V) (x y z : V) : Bool :=
  G x z && G y z && (s x z == (s x y ^^ s y z))
def step (s : Rel V) (L : List V) (t : Nat) (G : Rel V) : Rel V :=
  fun x y => G x y && decide (t ≤ L.countP (balanced s G x y))

theorem deg (L : List V) (s G : Rel V) (X : V → Bool) (x : V) (i : Bool) :
    (nodes L).countP (fun y => cover s G (x,i) y && dup X y) =
    L.countP (fun y => G x y && X y) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    rw [show nodes (z::zs) = (z,false)::(z,true)::nodes zs from rfl,
        List.countP_cons,List.countP_cons,ih,List.countP_cons]
    cases h : (i ^^ s x z) <;> simp [cover,dup,h]

theorem coreRounds (s G : Rel V) (L : List V) (k r : Nat) (X : V → Bool) :
    rounds (core (nodes L) (cover s G) k) (dup X) r = dup (rounds (core L G k) X r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [rounds,rounds,ih]
    funext ⟨x,i⟩
    simp only [core,deg]
    rfl

theorem tri (L : List V) (s G : Rel V) (x y : V) (i : Bool) :
    (nodes L).countP (U (cover s G) (x,i) (y,i ^^ s x y)) =
    L.countP (balanced s G x y) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    rw [show nodes (z::zs) = (z,false)::(z,true)::nodes zs from rfl,
        List.countP_cons,List.countP_cons,ih,List.countP_cons]
    simp only [U,cover,balanced]
    by_cases c : s x y = true <;> by_cases a : s x z = true <;> by_cases b : s y z = true <;> cases i <;>
      simp [a,b,c]

theorem trussStep (s G : Rel V) (L : List V) (t : Nat) :
    und (nodes L) t (cover s G) = cover s (step s L t G) := by
  funext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : j = (i ^^ s x y)
  · subst j
    simp only [und,tri]
    simp [cover,step]
  · have no : (j == (i ^^ s x y)) = false := by
      cases w : (j == (i ^^ s x y))
      · rfl
      · exact (h (eq_of_beq w)).elim
    simp [und,cover,no]

theorem trussRounds (s G : Rel V) (L : List V) (t r : Nat) :
    rounds (und (nodes L) t) (cover s G) r = cover s (rounds (step s L t) G r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rounds,rounds,ih,trussStep]

-- Fix one representative root on a nonempty clique. Its label forces all labels.
def Consistent (s : Rel V) (S : V → Prop) (f : V → Bool) :=
  ∀ x, S x → ∀ y, S y → x ≠ y → f y = (f x ^^ s x y)
def Tagged (S : V → Prop) (f : V → Bool) (u : V × Bool) := S u.1 ∧ u.2 = f u.1

theorem uniqueTag {s : Rel V} {S : V → Prop} {f g : V → Bool}
    (a : Consistent s S f) (b : Consistent s S g)
    {x : V} (sx : S x) (e : f x = g x) : Tagged S f = Tagged S g := by
  funext ⟨y,i⟩
  by_cases sy : S y
  · have k : f y = g y := by
      by_cases n : x = y
      · exact n ▸ e
      rw [a x sx y sy n,b x sx y sy n,e]
    simp [Tagged,k]
  · simp [Tagged,sy]

theorem switchTag {s : Rel V} {S : V → Prop} {f : V → Bool}
    (a : Consistent s S f) : Consistent s S (fun x => !(f x)) := by
  intro x sx y sy n
  simp only [a x sx y sy n]
  cases f x <;> cases s x y <;> rfl

theorem tagChange {s t : Rel V} {S : V → Prop} {f : V → Bool}
    (a : Consistent s S f) :
    Consistent t S f ↔ ∀ x, S x → ∀ y, S y → x ≠ y → s x y = t x y := by
  constructor
  · intro b x sx y sy n
    have := (a x sx y sy n).symm.trans (b x sx y sy n)
    cases h : f x <;> simp [h] at this <;> exact this
  · intro same x sx y sy n
    rw [← same x sx y sy n]
    exact a x sx y sy n

#print axioms coreRounds
#print axioms trussRounds
#print axioms uniqueTag
#print axioms tagChange
end SignCover
