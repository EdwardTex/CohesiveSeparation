import Std

/- A maximal run of mutual steps ends with a strict step. The internal
   records receive one key from each side, and have no other source.
   The input receives nothing from this run. -/
namespace PairRelay

def first (xs : List Prop) (input : Prop) := xs.headD input

def valid : Prop → List Prop → Prop → Prop
  | _, [], _ => True
  | left, q :: xs, input =>
    (q → left ∧ first xs input) ∧ valid q xs input

theorem force (xs : List Prop) (left input : Prop)
    (h : valid left xs input) (u : first xs input) : input := by
  induction xs generalizing left with
  | nil => exact u
  | cons _ _ ih => exact ih _ h.2 (h.1 u).2

theorem fill (n : Nat) (left input : Prop) (p : left) (q : input) :
    ∃ xs, xs.length = n ∧ valid left xs input ∧ first xs input := by
  induction n generalizing left with
  | zero => exact ⟨[],rfl,trivial,q⟩
  | succ _ ih =>
    obtain ⟨xs,m,h,u⟩ := ih True trivial
    exact ⟨True :: xs,by simp [m],⟨fun _ => ⟨p,u⟩,h⟩,trivial⟩

def enabled (n : Nat) (active input : Prop) :=
  ∃ x y : List Prop, x.length = n ∧ y.length = n ∧
    valid True x input ∧ valid True y input ∧
    (first x input → active) ∧ first x input ∧ first y input

theorem switch (n : Nat) (active input : Prop) :
    enabled n active input ↔ active ∧ input := by
  constructor
  · rintro ⟨x,_,_,_,v,_,on,h,_⟩
    exact ⟨on h,force x True input v h⟩
  rintro ⟨a,b⟩
  obtain ⟨x,n,h,t⟩ := fill n True input trivial b
  exact ⟨x,x,n,n,h,h,fun _ => a,t,t⟩

-- For a nonempty run the marked record really is a first port,
-- and a broken first port kills all internal records in that copy.
theorem dead (xs : List Prop) (left input : Prop) (h : valid left xs input)
    (cut : ¬left) : ∀ p ∈ xs, ¬p := by
  induction xs generalizing left with
  | nil => simp
  | cons a xs ih =>
    have n : ¬a := fun p => cut (h.1 p).1
    intro p m
    rcases List.mem_cons.mp m with rfl|k
    · exact n
    exact ih a h.2 n p k

end PairRelay
