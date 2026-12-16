import Std

namespace FiveBlocks

-- Bit i stands for point i. Masks of the eight old six-point simplices
-- are A0,...,A4 followed by F1+7,F2+7,F3+7.
def backups : List Nat := [190,125,123,119,111,252,250,246]
def main := 63
def side := 1904
def signal := [190,111,side]
def probe := [190,125,111,252]

def facets (s : Nat) : List Nat :=
  ((List.range 11).filter (fun i => s.testBit i)).map (fun i => s - 2^i)

def family (ss : List Nat) := (ss.flatMap facets).eraseDups

def inter (e f g : Nat) : Bool :=
  (e &&& f) != 0 && (e &&& g) != 0 && (f &&& g) != 0 && (e &&& f &&& g) == 0

-- 0 means no payment. Otherwise both points of the payment must occur.
def ok (l : List Nat) (pay e : Nat) : Bool :=
  (pay != 0 && (e &&& pay) == pay) || l.any fun f =>
    (e &&& f) != 0 && l.any fun g => inter e f g

def viable (ss : List Nat) (pay : Nat) :=
  (family ss).all (ok (family ss) pay)

-- Each excluded simplex has a facet failing even in the full family.
def upper (all keep : List Nat) (pay : Nat) :=
  all.all fun s => keep.contains s || (facets s).any fun e => !(ok (family all) pay e)

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem signalLower : (viable signal 0 && viable (main::signal) 0) = true := by decide
theorem signalUpper :
    upper (main::side::backups) (main::signal) 17 = true := by decide
theorem signalRead :
    (family signal).length = 18 ∧ (family (main::signal)).length = 22 ∧
    ((family signal).any (fun e => (e &&& 17) == 17)) = false ∧
    ((family (main::signal)).any (fun e => (e &&& 17) == 17)) = true := by decide

theorem probeLower : (viable probe 12 && viable (main::probe) 12) = true := by decide
theorem probeUpper :
    upper (main::backups) (main::probe) 12 = true := by decide
theorem probeOff : upper (main::backups) [] 0 = true := by decide
theorem probeRead :
    (family probe).length = 21 ∧ (family (main::probe)).length = 24 ∧
    ((family probe).any (fun e => (e &&& 12) == 12)) = true := by decide

end FiveBlocks
