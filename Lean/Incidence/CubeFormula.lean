import CubeGame

open ChainDepth
namespace CubeDepth

-- A single positive occurrence of the suffix. All other summands are local.
def extend (a b x ht lt hu lu g tail : Bool) :=
  (a && b && (lt || g)) || (ht && x && lu) || (ht && (hu || x) && tail)

theorem positive (a b x ht lt hu lu g f tail : Bool) (t : ht ≤ lt) (u : hu ≤ lu)
    (matched : hu = !x → f = tail) :
    (if a && b then lt || g else ht && (if x then lu || f else hu && f)) =
      extend a b x ht lt hu lu g tail := by
  decide +revert

theorem substitute (a b x : Bool) (t u : Block) (g f tail : Bool)
    (matched : guardBit false u = !x → f = tail) :
    switch (a && b) t (switch x u f f) g =
      extend a b x (guardBit false t) (guardBit true t)
        (guardBit false u) (guardBit true u) g tail :=
  positive a b x _ _ _ _ g f tail (order t) (order u) matched

-- For a legal choice, b is the negative literal of a. A double choice
-- ignores the suffix and a missing choice must blank its matrix.
theorem validChoice (a b : Bool) (h : (a && b) = false) (p : (a || b) = true) :
    b = !a := by decide +revert

-- Expanding nested local OR and AND gates gives an OR of prefix products.
def cascade : List (Bool × Bool) → Bool → Bool
  | [], w => w
  | (a,b)::l, w => a || (b && cascade l w)

def terms : List (Bool × Bool) → Bool → Bool → List Bool
  | [], p, w => [p && w]
  | (a,b)::l, p, w => (p && a) :: terms l (p && b) w

theorem expand (l : List (Bool × Bool)) (p w : Bool) :
    (terms l p w).any id = (p && cascade l w) := by
  induction l generalizing p with
  | nil => simp [terms,cascade]
  | cons h l ih =>
    obtain ⟨a,b⟩ := h
    simp only [terms,List.any_cons,id_eq,ih,cascade]
    cases p <;> simp

end CubeDepth
