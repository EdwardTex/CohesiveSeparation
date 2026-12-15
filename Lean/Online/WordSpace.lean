import WordHosts

namespace WordRAM
open Online
variable {w d : Nat} {M : Matrix d}

/- A physical address uses four bank bits above the simulated address.
   Banks 0..11 store a row, 12 is the input and 13 is the output. -/
def addr (b : Fin 16) (a : W w) : W (w+4) := BitVec.ofNat (w+4) (b.val * 2^w + a.toNat)

private theorem block (i : Nat) (a : W w) :
    i * 2^w + a.toNat < (i+1) * 2^w := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left a.isLt _

theorem address (b : Fin 16) (a : W w) :
    (addr b a).toNat = b.val * 2^w + a.toNat := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  rw [Nat.pow_add,Nat.mul_comm (2^w)]
  exact Nat.lt_of_lt_of_le (block _ _) (Nat.mul_le_mul_right _ b.isLt)

theorem disjoint {b c : Fin 16} {a z : W w} (h : addr b a = addr c z) :
    b = c ∧ a = z := by
  have e := congrArg BitVec.toNat h
  rw [address,address] at e
  have r : b.val = c.val := by
    rcases Nat.lt_trichotomy b.val c.val with l|l|l
    · have := Nat.lt_of_lt_of_le (block b.val a) (Nat.mul_le_mul_right (2^w) l)
      omega
    · exact l
    · have := Nat.lt_of_lt_of_le (block c.val z) (Nat.mul_le_mul_right (2^w) l)
      omega
  rw [r] at e
  exact ⟨Fin.ext r,BitVec.eq_of_toNat_eq (Nat.add_left_cancel e)⟩

structure Six (w : Nat) where
  tag : W w
  a : W w
  b : W w
  c : W w
  d : W w
  e : W w

def num (i : Fin 16) := BitVec.ofNat w i.val
def reg (i : Reg) : W w := num ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩
def asReg (x : W w) : Reg := ⟨x.toNat % 8,Nat.mod_lt _ (by decide)⟩
def opNum : Op → Fin 16
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4
  | .band => 5 | .bor => 6 | .xor => 7 | .shl => 8 | .shr => 9
def asOp : Nat → Op
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div | 4 => .mod
  | 5 => .band | 6 => .bor | 7 => .xor | 8 => .shl | _ => .shr

def pack : Inst w → Six w
  | .lit i v n => ⟨num 0,reg i,v,n,0,0⟩
  | .alu op i j k n => ⟨num 1,num (opNum op),reg i,reg j,reg k,n⟩
  | .load i j n => ⟨num 2,reg i,reg j,n,0,0⟩
  | .store i j n => ⟨num 3,reg i,reg j,n,0,0⟩
  | .lt i j y n => ⟨num 4,reg i,reg j,y,n,0⟩
  | .ret i => ⟨num 5,reg i,0,0,0,0⟩

def unpack (s : Six w) : Inst w :=
  match s.tag.toNat with
  | 0 => .lit (asReg s.a) s.b s.c
  | 1 => .alu (asOp s.a.toNat) (asReg s.b) (asReg s.c) (asReg s.d) s.e
  | 2 => .load (asReg s.a) (asReg s.b) s.c
  | 3 => .store (asReg s.a) (asReg s.b) s.c
  | 4 => .lt (asReg s.a) (asReg s.b) s.c s.d
  | _ => .ret (asReg s.a)

theorem small (h : 4 ≤ w) (i : Fin 16) : (num (w:=w) i).toNat = i.val := by
  rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem unpack_pack (h : 4 ≤ w) (i : Inst w) : unpack (pack i) = i := by
  have r (j : Reg) : asReg (reg (w:=w) j) = j := by
    apply Fin.ext
    simp only [reg,asReg,small h,Nat.mod_eq_of_lt j.isLt]
  have t (o : Op) : asOp (opNum o).val = o := by cases o <;> rfl
  cases i <;> simp only [pack,unpack,small h,r,t] <;> rfl

structure Row (w : Nat) where
  rom : Six w
  base : W w
  stamp : W w
  data : W w
  opcode : W w
  left : W w
  right : W w

abbrev Banks (w : Nat) := W w → Row w

def Layout.command (l : Layout M w) (i : Nat) :=
  if h : i ≤ slots d then insert (l.edge ⟨i,Nat.lt_succ_of_le h⟩) else probe l.mark

def image (p : Code w) (base : Heap w) (l : Layout M w) : Banks w :=
  fun a =>
    let c := l.command a.toNat
    ⟨pack (p a),base a,0,0,num (if c.query then 1 else 0),c.left,c.right⟩

/- Install a row at each simulated address, counting individual word stores.
   The loop cursor is a physical (w+4)-bit quantity. -/
def fill (src initial : Banks w) : Nat → Banks w × Nat
  | 0 => (initial,0)
  | n+1 =>
    let z := fill src initial n
    let i := BitVec.ofNat w n
    (fun j => if j = i then src i else z.1 j,z.2+12)

theorem filled (src initial : Banks w) (n : Nat) (b : n ≤ 2^w) :
    (fill src initial n).2 = 12*n ∧
    ∀ a, a.toNat < n → (fill src initial n).1 a = src a := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    obtain ⟨e,t⟩ := ih (by omega)
    simp only [fill,e,Nat.mul_succ]
    refine ⟨trivial,fun a l => ?_⟩
    split
    · rename_i eq; rw [eq]
    · rename_i ne
      apply t
      have ne' : a.toNat ≠ n := fun q => ne (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),q]))
      omega

def install (p : Code w) (base : Heap w) (l : Layout M w) (initial : Banks w) :=
  fill (image p base l) initial (2^w)
def program (m : Banks w) : Code w := fun a => unpack (m a).rom
def original (m : Banks w) : Heap w := fun a => (m a).base
def work (m : Banks w) : Cache w := ⟨fun a => (m a).stamp,fun a => (m a).data⟩
def commandAt (m : Banks w) (i : Nat) : Call w :=
  let t := m (BitVec.ofNat w i)
  ⟨t.opcode.toNat != 0,t.left,t.right⟩

theorem installed (p : Code w) (base : Heap w) (l : Layout M w) (initial : Banks w)
    (h : 4 ≤ w) :
    let z := install p base l initial
    z.2 = 12*2^w ∧ program z.1 = p ∧ original z.1 = base ∧ work z.1 = empty w ∧
    ∀ i, i < 2^w → commandAt z.1 i = l.command i := by
  obtain ⟨a,b⟩ := filled (image p base l) initial _ (Nat.le_refl (2^w))
  have eq : (install p base l initial).1 = image p base l := funext fun i => b i i.isLt
  dsimp only
  rw [eq]
  refine ⟨a,funext fun i => unpack_pack h (p i),rfl,rfl,fun i bi => ?_⟩
  simp only [commandAt,image,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bi,small h]
  cases l.command i with | mk q a b => cases q <;> rfl

end WordRAM
