import WordBanks

namespace WordRAM
variable {w : Nat} {X : Type}

/- A session can time out, including during the last operation. The
   machine that runs a session has no access to the suffix of the stream. -/
structure Batch (w : Nat) where
  cache : Cache w
  bits : List Bool
  ticks : Nat
  reads : Nat
  writes : Nat

def serve (p : Code w) (base : Heap w) (f : Nat) (issue : X → Tape w) :
    Nat → Cache w → List X → Batch w
  | _, c, [] => ⟨c,[],0,0,0⟩
  | q, c, x::xs =>
    let a := once p base f q c (issue x)
    let b := serve p base f issue (q+1) a.state xs
    ⟨b.cache,a.answer.getD true :: b.bits, a.ticks+b.ticks,
      a.reads+b.reads,a.writes+b.writes⟩

/- One tick outside the interpreter for emission and advancing the
   generation. Input is exposed as a read-only tape, charged by run. -/
def time (b : Batch w) := b.ticks + b.bits.length
def traffic (b : Batch w) := b.reads + b.writes + b.bits.length

structure Contract (p : Code w) (base : Heap w) (issue : X → Tape w)
    (target : X → Bool) (budget slots : Nat) : Prop where
  length : ∀ x, (issue x).length ≤ slots
  solves : ∀ x, ∃ n h, Session p base false (issue x) n h (target x) ∧
    (target x = false → n ≤ budget)

variable {p : Code w} {base : Heap w} {issue : X → Tape w}
    {target : X → Bool} {budget slots q : Nat} {c : Cache w}

def fuel (budget slots : Nat) := budget+slots+1

theorem stream (h : Contract p base issue target budget slots)
    (xs : List X) (room : q+xs.length < 2^w) (start : clean c q) :
    let b := serve p base (fuel budget slots) issue q c xs
    b.bits = xs.map target ∧ clean b.cache (q+xs.length) ∧
    b.ticks ≤ xs.length * fuel budget slots ∧
    b.reads+b.writes ≤ xs.length * (8*fuel budget slots) := by
  induction xs generalizing q c with
  | nil => simp [serve,start]
  | cons x xs ih =>
    obtain ⟨_,_,u,t⟩ := h.solves x
    have limit : target x = false → _ := fun r =>
      Nat.succ_le_succ (Nat.add_le_add (t r) (h.length x))
    simp only [List.length_cons] at room
    obtain ⟨a,b,d,e⟩ := bounded (f:=fuel budget slots) u limit (by omega) start
    obtain ⟨v,l,y,z⟩ := ih (q:=q+1) (by omega) b
    simp only [serve,List.length_cons,List.map,a,v,Nat.succ_mul xs.length]
    refine ⟨trivial,?_,by omega,by omega⟩
    rw [show q+(xs.length+1) = q+1+xs.length by omega]
    exact l

theorem online (h : Contract p base issue target budget slots)
    (xs : List X) (room : xs.length < 2^w) :
    let b := serve p base (fuel budget slots) issue 0 (empty w) xs
    b.bits = xs.map target ∧
    time b ≤ xs.length * (budget+slots+2) ∧
    traffic b ≤ xs.length * (8*(budget+slots+1)+1) := by
  have z : clean (empty w) 0 := by intro a; simp [empty]
  obtain ⟨a,_,t,m⟩ := stream h xs (by simpa) z
  refine ⟨a,?_,?_⟩
  · simp only [time,a,List.length_map,show budget+slots+2 = fuel budget slots + 1 from rfl,
      Nat.mul_add,Nat.mul_one]
    unfold fuel at *
    omega
  · simp only [traffic,a,List.length_map,
      show 8*(budget+slots+1)+1 = 8*fuel budget slots+1 from rfl]
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right m _

/- Tag, budget, and tape cursors are bounded counters. These are the
   only counters needed at runtime. Totals are mathematical observables. -/
structure Fits (w rounds budget slots : Nat) : Prop where
  opcode : 4 ≤ w
  generations : rounds < 2^w
  clock : fuel budget slots < 2^w

def charge (rounds budget slots : Nat) := rounds * (budget+slots+2)

theorem safe {rounds spent pos gen : Nat} (h : Fits w rounds budget slots)
    (a : spent ≤ fuel budget slots) (b : pos ≤ slots) (t : gen ≤ rounds) :
    (BitVec.ofNat w spent).toNat = spent ∧ (BitVec.ofNat w pos).toNat = pos ∧
      (BitVec.ofNat w gen).toNat = gen := by
  have u := h.clock
  have r := h.generations
  have v : pos ≤ fuel budget slots := by unfold fuel; omega
  simp only [BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

end WordRAM
