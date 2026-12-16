import Std
namespace StarShare

-- The two shared input bits are a and b. The four other bits are
-- c00,c01,c10,c11 with all remaining inputs fixed.
def port (a b p q r s : Bool) : Prop :=
  s = true ∧
  3 ≤ 1 + a.toNat + b.toNat + (q || r).toNat + p.toNat ∧
  3 ≤ 2 + a.toNat + q.toNat ∧
  3 ≤ 2 + b.toNat + r.toNat

def choose (a b p q r s : Bool) :=
  if a then (if b then s else r) else (if b then q else p)

theorem truth (a b p q r s : Bool) (pq : p = true → q = true)
    (pr : p = true → r = true) (qs : q = true → s = true) (rs : r = true → s = true) :
    port a b p q r s ↔ choose a b p q r s = true := by
  unfold port
  revert a b p q r s
  decide

-- An input edge or the permanent leaf edge alone cannot sustain a
-- contact after all the requested gate columns have disappeared.
theorem silent (a b : Bool) :
    a.toNat + b.toNat < 3 ∧ 1 + a.toNat < 3 ∧ 1 + b.toNat < 3 := by
  cases a <;> cases b <;> decide

theorem shift (k d : Nat) (h : 3 ≤ k) : k ≤ k-3+d ↔ 3 ≤ d := by omega
theorem ceiling (k d : Nat) (h : 3 ≤ k) : k+1 ≤ k-3+d ↔ 4 ≤ d := by omega

-- Cost counts nonempty, disjoint bundles. Equality only needs singles
-- and pairs. Larger bundles cannot improve the lower bound.
theorem cost (m singles others edges allowed : Nat)
    (split : m = singles + others) (limit : singles ≤ allowed)
    (count : singles + 2*others ≤ edges) : 2*m-allowed ≤ edges := by omega

theorem exactCost (m n : Nat) (h : n ≤ m) :
    n + 2*(m-n) = 2*m-n := by omega

-- The positive differences of the eight marks are nonzero and distinct.
def marks := [0,1,4,9,15,22,32,34]
def diff : List Nat :=
  marks.flatMap (fun i => (marks.filter (fun j => i < j)).map (fun j => j-i))

theorem ruler : diff.length = 28 ∧ diff.Nodup ∧
    diff.all (fun i => 0 < i && i ≤ 34) = true := by decide

theorem noWrap (m a b : Nat) (n : 69 ≤ m) (p : a ≤ 34) (q : b ≤ 34) :
    a < m-b := by omega

end StarShare
