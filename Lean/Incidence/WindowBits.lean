import Std

namespace WindowBits

-- Coefficients of a polynomial multiplied by (1+X)^n over GF(2).
abbrev Row := Int → Bool
def shift (k : Nat) (a : Row) : Row := fun i => a i ^^ a (i-k)
def advance : Nat → Row → Row
  | 0,a => a
  | n+1,a => shift 1 (advance n a)

theorem add (m n : Nat) (a : Row) :
    advance (m+n) a = advance n (advance m a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,advance,ih]; rfl

theorem twice (k : Nat) (a : Row) :
    shift k (shift k a) = shift (k+k) a := by
  funext i
  unfold shift
  rw [show i-(↑k: Int)-↑k = i-↑(k+k : Nat) by omega]
  generalize a i = b
  generalize a (i-↑k) = c
  generalize a (i-↑(k+k : Nat)) = d
  cases b <;> cases c <;> cases d <;> rfl

theorem power (j : Nat) (a : Row) : advance (2^j) a = shift (2^j) a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [Nat.pow_succ,Nat.mul_two,add,ih,ih,twice]

def unit : Row := fun i => decide (i = 0)

theorem outside (n : Nat) (i : Int) (h : i < 0 ∨ i > n) :
    advance n unit i = false := by
  induction n generalizing i with
  | zero => simp [advance,unit]; omega
  | succ n ih =>
    simp only [advance,shift]
    rw [ih i (by omega),ih _ (by omega)]
    rfl

theorem top (n : Nat) : advance n unit n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [advance,shift]
    rw [outside _ _ (by omega),show (↑(n+1 : Nat):Int)-↑(1:Nat) = n by omega,ih]
    rfl

theorem block (j m b : Nat) (i : Int) (h : i < 2*(↑(2^j : Nat):Int)) :
    advance (b+2^j*m) unit i =
      (advance b unit i ^^ (decide (m%2 = 1) && advance b unit (i-↑(2^j : Nat)))) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,add,power]
    unfold shift
    have nn : (0:Int) ≤ ↑(2^j : Nat) := Int.ofNat_nonneg _
    rw [ih i h,ih _ (by omega),outside b (i-↑(2^j : Nat)-↑(2^j : Nat)) (by omega)]
    have q : (m+1)%2 = 1 ↔ ¬m%2 = 1 := by omega
    simp only [q,decide_not]
    generalize advance b unit i = a
    generalize advance b unit (i-↑(2^j : Nat)) = c
    cases a <;> cases c <;> cases decide (m%2 = 1) <;> rfl

-- At the first selected order of the high block the change is parity.
-- Below that block and strictly above that order all bits are fixed.
theorem pivot (j m b : Nat) (h : b < 2^j) :
    advance (b+2^j*m) unit (↑(2^j : Nat)+b) = decide (m%2 = 1) := by
  rw [block _ _ _ _ (by omega),outside b _ (by omega),
    show (↑(2^j : Nat):Int)+b-↑(2^j : Nat) = b by omega,top]
  simp

theorem fixed (j m b : Nat) (i : Int) (h : i < 2*(↑(2^j : Nat):Int))
    (a : i < ↑(2^j : Nat) ∨ i > ↑(2^j : Nat)+b) :
    advance (b+2^j*m) unit i = advance b unit i := by
  rw [block _ _ _ _ h,outside b (i-↑(2^j : Nat)) (by omega)]
  simp

end WindowBits
