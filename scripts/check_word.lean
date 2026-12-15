import WordDriver

open WordRAM Online
namespace CheckWord

def testCode : Code 6 := fun i => match i.toNat with
  | 0 => .lit 3 1 1
  | 1 => .lt 0 3 2 4
  | 2 => .store 1 2 3
  | 3 => .ret 2
  | 4 => .load 4 1 5
  | _ => .ret 4

def zero : Heap 6 := fun _ => 0
def wr (x : W 6) := some (WordRAM.insert (63,x))
def rd : Option (Call 6) := some (probe (63,0))

def verify (b : Bool) (name : String) : IO Unit :=
  unless b do throw (IO.userError name)

/- Exercise both interfaces on all streams of two pairs at n=1.
   A slot for each input bit stores its presence. The mandatory last
   update stores to address 2. The same program reads the conjunction
   on every return, including the optional final query. -/
def productCode : Code 6 := fun i => match i.toNat with
  | 0 => .lit 3 1 1
  | 1 => .lt 0 3 2 3
  | 2 => .store 1 2 3
  | 3 => .load 6 7 4
  | 4 => .load 5 3 5
  | 5 => .alu .band 6 6 5 6
  | _ => .ret 6

def table : Banks 6 := fun x =>
  ⟨pack (productCode x),0,0,0,if x == 3 then 1 else 0,x,1⟩

def pairs : List (InputBits 0) :=
  [false,true].flatMap (fun i => [false,true].map (fun j => (fun _ => i,fun _ => j)))

def checks : IO Unit := do
  let t := [none,wr 7,wr 0,rd]
  let a := once testCode zero 17 0 (empty 6) t
  verify (a.answer == some false && a.reads == 87 && a.writes == 4 && a.ticks == 17)
    "last tick, repeated writes, and zero slot"
  verify ((once testCode zero 16 0 (empty 6) t).answer == none) "one tick short"
  let b := once testCode zero 4 0 (empty 6) [wr 7]
  verify (b.answer == none && b.state.data 63 == 7 && b.state.stamp 63 == 1)
    "timeout following a store"
  let c := once testCode zero 6 1 b.state [rd]
  verify (c.answer == some false && c.reads == 30 && c.writes == 0) "isolation"
  let v := serve testCode zero 6 id 0 (empty 6) [[wr 7,rd],[rd],[wr 0]]
  verify (v.bits == [true,false,false] && time v == 21 && traffic v == 97)
    "timeout default and stream charges"
  verify (Layout.bill 7 4 t == 18 && evalOp (63 : W 6) 1 .add == 0 &&
    evalOp (1 : W 6) 6 .shl == 0 && (addr 15 (63 : W 6)).toNat == 1023)
    "amortization, word arithmetic, address boundary"
  for mode in [Interface.changed,Interface.membership] do
    for x in pairs do
      for y in pairs do
        let a := driver table mode 35 [x,y]
        verify (a.bits == [x,y].map fun p => p.1 0 && p.2 0) "product"
  IO.println "PASS. RAM cutoffs, word charges, isolation and 32 two-pair streams."

end CheckWord

def main : IO Unit := CheckWord.checks
