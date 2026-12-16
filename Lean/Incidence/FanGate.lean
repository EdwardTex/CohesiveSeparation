import FiveBlocks

namespace FanGate
open FiveBlocks

-- Each of the six old blocks is a six-set. The edit adds exactly
-- two six-sets, both contained in the same new seven-set.
def old := [126,125,123,119,111,252]
def post := 95 :: 63 :: old
def seven := 127
def mid := [111,252]
def onPool := 95 :: 63 :: mid
def wire := 12
def sevens := facets 255
def sixes := (sevens.flatMap facets).eraseDups
def complete (pool : List Nat) (s : Nat) := (facets s).all pool.contains
def exact (ss : List Nat) :=
  sixes.all fun s => complete (family ss) s == ss.contains s

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000

theorem inventory : exact old = true ∧ exact post = true ∧
    sevens.filter (complete old) = [] ∧ sevens.filter (complete post) = [seven] ∧
    (facets seven).filter old.contains = [126,125,123,119,111] := by decide

theorem edit : (family old).length = 25 ∧ (family post).length = 26 ∧
    (family old).contains 31 = false ∧ (family post).contains 31 = true := by decide

theorem closed : upper old mid wire = true ∧ upper mid [] wire = true ∧
    upper post [] 0 = true := by decide

theorem live : upper post onPool wire = true ∧ viable onPool wire = true ∧
    (family onPool).length = 21 ∧ (family onPool).contains 31 = true ∧
    (family onPool).any (fun e => (e &&& wire) == wire) = true := by decide

end FanGate
