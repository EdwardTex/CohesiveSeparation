import Std

/- A fixed instruction set. The procedure receives only its opcode
   and two word arguments. Its only persistent state is its memory. -/
namespace WordRAM
abbrev W (w : Nat) := BitVec w
abbrev Heap (w : Nat) := W w → W w
abbrev Reg := Fin 8
variable {w : Nat}

structure Call (w : Nat) where
  query : Bool
  left : W w
  right : W w
  deriving Repr, DecidableEq

structure CPU (w : Nat) where
  pc : W w
  regs : Reg → W w

def boot (c : Call w) : CPU w :=
  ⟨0, fun i => if i = 0 then (if c.query then 1 else 0)
               else if i = 1 then c.left else if i = 2 then c.right else 0⟩

def set (s : CPU w) (dst : Reg) (x pc : W w) : CPU w :=
  ⟨pc, fun i => if i = dst then x else s.regs i⟩

inductive Op
  | add | sub | mul | div | mod | band | bor | xor | shl | shr
  deriving Repr, DecidableEq

def evalOp (a b : W w) : Op → W w
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a.udiv b
  | .mod => a.umod b
  | .band => a &&& b
  | .bor => a ||| b
  | .xor => a ^^^ b
  | .shl => if b.toNat < w then a <<< b.toNat else 0
  | .shr => if b.toNat < w then a >>> b.toNat else 0

inductive Inst (w : Nat)
  | lit (dst : Reg) (word next : W w)
  | alu (op : Op) (dst i j : Reg) (next : W w)
  | load (dst addr : Reg) (next : W w)
  | store (addr value : Reg) (next : W w)
  | lt (i j : Reg) (yes no : W w)
  | ret (i : Reg)
  deriving Repr, DecidableEq

abbrev Code (w : Nat) := W w → Inst w

def put (h : Heap w) (a z : W w) : Heap w := fun b => if b = a then z else h b

/- A request is decoded without observing any data memory. -/
inductive Action (w : Nat)
  | go (s : CPU w)
  | fetch (dest : Reg) (addr next : W w)
  | save (addr value : W w) (s : CPU w)
  | done (b : Bool)

def decode (p : Code w) (s : CPU w) : Action w :=
  match p s.pc with
  | .lit d v n => .go (set s d v n)
  | .alu op d i j n => .go (set s d (evalOp (s.regs i) (s.regs j) op) n)
  | .load d a n => .fetch d (s.regs a) n
  | .store a v n => .save (s.regs a) (s.regs v) ⟨n,s.regs⟩
  | .lt i j y n => .go ⟨if s.regs i < s.regs j then y else n,s.regs⟩
  | .ret i => .done (s.regs i != 0)

/- Both implementations use the same CPU. The two memory operations
   each carry an explicit data bus charge. -/
structure Bus (w : Nat) (M : Type) where
  read : M → W w → W w
  write : M → W w → W w → M
  loads : Nat
  stores : Nat

def plain (w : Nat) : Bus w (Heap w) := ⟨fun h a => h a,put,1,1⟩

inductive Control (w : Nat)
  | ready (last : Bool)
  | busy (s : CPU w)

structure Tick (w : Nat) (M : Type) where
  state : M
  control : Control w
  reads : Nat
  writes : Nat

variable {M : Type}
def step (b : Bus w M) (p : Code w) (h : M) (s : CPU w) : Tick w M :=
  match decode p s with
  | .go t => ⟨h,.busy t,0,0⟩
  | .fetch d a n => ⟨h,.busy (set s d (b.read h a) n),b.loads,0⟩
  | .save a v t => ⟨b.write h a v,.busy t,0,b.stores⟩
  | .done z => ⟨h,.ready z,0,0⟩

/- Dynamic cost excludes dispatch. Count the return instruction. -/
inductive Returns (p : Code w) : Heap w → CPU w → Nat → Heap w → Bool → Prop
  | ret {h s b} : (step (plain w) p h s).control = .ready b →
      Returns p h s 1 (step (plain w) p h s).state b
  | next {h s t n h' b} : (step (plain w) p h s).control = .busy t →
      Returns p (step (plain w) p h s).state t n h' b →
      Returns p h s (n+1) h' b

abbrev Tape (w : Nat) := List (Option (Call w))

/- A zero slot never calls the data structure or resets the last answer.
   Invocation lengths are summed, without any per-invocation bound. -/
inductive Session (p : Code w) : Heap w → Bool → Tape w → Nat → Heap w → Bool → Prop
  | nil {h b} : Session p h b [] 0 h b
  | skip {h b xs n h' z} : Session p h b xs n h' z →
      Session p h b (none::xs) n h' z
  | call {h b c m t y xs n h' z} : Returns p h (boot c) m t y →
      Session p t y xs n h' z → Session p h b (some c::xs) (m+n) h' z

structure Result (M : Type) where
  state : M
  answer : Option Bool
  ticks : Nat
  reads : Nat
  writes : Nat

def Result.pay (t : Result M) (r s : Nat) : Result M :=
  {t with ticks := t.ticks + 1, reads := t.reads + r, writes := t.writes + s}

/- One tick per slot, one per instruction, one final output tick.
   An instruction occupies six ROM words. The input banks have one
   enable bit and three fields for each command. -/
def run (b : Bus w M) (p : Code w) :
    Nat → M → Control w → Tape w → Result M
  | 0, h, _, _ => ⟨h,none,0,0,0⟩
  | _+1, h, .ready z, [] => ⟨h,some z,1,0,0⟩
  | f+1, h, .ready z, none::cs => (run b p f h (.ready z) cs).pay 1 0
  | f+1, h, .ready _, some c::cs => (run b p f h (.busy (boot c)) cs).pay 4 0
  | f+1, h, .busy s, cs =>
    let t := step b p h s
    (run b p f t.state t.control cs).pay (6+t.reads) t.writes

variable {p : Code w} {h h' : Heap w} {s : CPU w} {z v : Bool} {cs : Tape w} {n : Nat}

theorem invoke (e : Returns p h s n h' z) (xs : Tape w) (f : Nat) :
    (run (plain w) p f h (.busy s) xs).answer =
    (run (plain w) p (f-n) h' (.ready z) xs).answer := by
  induction e generalizing f with
  | ret q => cases f <;> simp [run,Result.pay,q]
  | next q _ ih =>
    cases f with
    | zero => simp [run]
    | succ f =>
      rw [run]
      simp only [Result.pay,q,Nat.succ_sub_succ_eq_sub]
      exact ih f

theorem exactTime (e : Session p h v cs n h' z) (f : Nat) :
    (run (plain w) p f h (.ready v) cs).answer =
      if n+cs.length+1 ≤ f then some z else none := by
  induction e generalizing f with
  | nil => cases f <;> simp [run]
  | skip _ ih =>
    cases f with
    | zero => simp [run]
    | succ f =>
      rw [run]
      simp only [Result.pay,ih,List.length_cons]
      split <;> split <;> first | rfl | omega
  | call q _ ih =>
    cases f with
    | zero => simp [run]
    | succ f =>
      rw [run]
      simp only [Result.pay,invoke q,ih,List.length_cons]
      split <;> split <;> first | rfl | omega
end WordRAM
