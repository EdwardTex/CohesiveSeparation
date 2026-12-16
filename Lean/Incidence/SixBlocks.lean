import Std

namespace SixBlocks

-- On nine points, a seven-point simplex is encoded by its two
-- omissions. A six-point record is encoded by its three omissions.
def old : List Nat := [257,258,260,264,144,160,48,12,6,10]
def main := 384
def post := main :: old
def added : List Nat := [67,69,73]
def edit := 448
def bits := [1,2,4,8,16,32,64,128,256]

def up (x : Nat) := (bits.filter (fun b => x &&& b == 0)).map (fun b => x ||| b)
def records (base : List Nat) := ((base.flatMap up) ++ added).eraseDups
def pairs := (bits.flatMap up).eraseDups
def full (l : List Nat) (x : Nat) := (up x).all l.contains
def exactFaces (ss : List Nat) :=
  pairs.all (fun x => full (records ss) x == ss.contains x)
def exclusive (ss : List Nat) :=
  ss.all (fun x => (up x).any (fun f => ss.all (fun y => y == x || (y &&& f) != y)))

-- Complement triples of an intersection triangle must partition the
-- nine points. Two disjoint pairs outside f can always be extended.
def paid (ss : List Nat) (wire : Bool) (f : Nat) :=
  (wire && (f &&& 3) == 0) ||
    ss.any (fun a => (a &&& f) == 0 && ss.any (fun b => (b &&& (a ||| f)) == 0))
def step (ss : List Nat) (wire : Bool) :=
  ss.filter (fun s => (up s).all (paid ss wire))
def twice (ss : List Nat) (wire : Bool) := step (step ss wire) wire

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem inventory : (exactFaces old && exactFaces post && exclusive post) = true := by decide
theorem oneEdit :
    (records old).length = 60 ∧ (records post).length = 61 ∧
    (records old).contains edit = false ∧ (records post).contains edit = true := by decide
theorem noExtension : (bits.any (full post)) = false := by decide
theorem dormant : twice old false = [] ∧ twice old true = [] ∧ twice post false = [] := by decide
theorem awake : twice post true = [384,48,12] ∧
    step [384,48,12] true = [384,48,12] := by decide

end SixBlocks
