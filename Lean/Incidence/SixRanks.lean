import SixBlocks

namespace SixRanks
open SixBlocks

-- Start from empty omissions. Each up step removes one more point.
def layer : Nat → List Nat
  | 0 => [0]
  | n+1 => ((layer n).flatMap up).eraseDups

def sub (x y : Nat) := (x &&& y) == x
def score (w : List Nat) (x : Nat) := (w.filter (fun f => sub f x)).length
def trim (w dead : List Nat) :=
  w.filter (fun f => !(dead.any (sub f)))

-- The old lower cover contains all subfaces of old simplices. At rank
-- five it omits nine objects covered only by standalone records.
def lower (r a b : Nat) :=
  let all := layer (9-r)
  let outside := all.filter (fun x => score old x == 0)
  let recs := trim (records old) outside
  all.all (fun x =>
    (score old x != 0 || !(sub main x)) &&
    (score old x == 0 || (decide (a ≤ score recs x) && decide (b ≤ score old x))))

-- A successful sequence removes some subface of the edit.
def rounds (a b : Nat) (all recs ss : List Nat) : List Nat → Bool
  | [] => false
  | n::ns =>
    let drop := all.filter (fun x => decide (score recs x ≤ a) && decide (score ss x ≤ b))
    drop.length == n &&
      (if ns.isEmpty then drop.any (sub edit)
       else rounds a b (all.filter (fun x => !(drop.contains x))) (trim recs drop)
         (trim ss drop) ns)

def certificate (r a b : Nat) (counts : List Nat) :=
  lower r a b && rounds a b (layer (9-r)) (records post) post counts

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem rankTwo : certificate 2 20 4 [3,30] = true := by decide
theorem rankThree : certificate 3 10 2 [9,29] = true := by decide
theorem rankFour : certificate 4 4 1 [9,41,71] = true := by decide
theorem rankFive : certificate 5 2 1 [57,58] = true := by decide

end SixRanks
