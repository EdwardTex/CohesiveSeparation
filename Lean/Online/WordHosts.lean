import WordAPI

namespace WordRAM
open Online SilentCore HostSize
variable {V : Type} {d w : Nat} (M : Matrix d)

structure Label (V : Type) (w : Nat) where
  id : V → W w
  unique : ∀ x y, id x = id y → x = y

private theorem recover [DecidableEq V] (xs : List V) (x : V) (h : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : y = x
    · simp [List.idxOf_cons,e]
    · have a : x ∈ ys := by simpa [Ne.symm e] using h
      simp [List.idxOf_cons,show (y == x) = false by simp [e],ih a]

theorem number {k : Nat} (cover : Size V k) (cap : k ≤ 2^w) : Nonempty (Label V w) := by
  classical
  obtain ⟨xs,b,t⟩ := cover
  have l (x : V) := Nat.lt_of_lt_of_le (List.idxOf_lt_length (t x trivial)) (Nat.le_trans b cap)
  refine ⟨⟨fun x => BitVec.ofNatLT _ (l x),fun x y h => ?_⟩⟩
  have eq := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNatLT] at eq
  have z := recover xs x (t x trivial)
  rw [eq,recover xs y (t y trivial)] at z
  exact (Option.some.inj z).symm

structure Names (M : Matrix d) (w : Nat) where
  vertex : Label (Vertex (Site d)) w
  triangle : Label (TriangleCap.Point (envelope M) 3) w
  row : Label (ButterflyCap.Rows (directed M) 3) w
  col : Label (ButterflyCap.Cols (directed M) 3) w
  two : Label (TwoBirthHost.Node (directed M)) w

theorem names (cap : 6889*square d ≤ 2^w) : Nonempty (Names M w) := by
  obtain ⟨a,_,b,_,c,e,_⟩ := quadratic M (fun _ => False) (fun _ => False) 0
  have f := (TwoBirthHost.sparse M (fun _ => False) (fun _ => False) 0).1
  exact ⟨⟨Classical.choice (number a (w:=w) (by omega)),Classical.choice (number b cap),
    Classical.choice (number c (w:=w) (by omega)),Classical.choice (number e (w:=w) (by omega)),
    Classical.choice (number f (w:=w) (by omega))⟩⟩

abbrev root (M : Matrix d) := Arc M (fun _ => False) (fun _ => False)
theorem idle (x : InputBits d) (j : Slot d) (e : enabled x j.val = false) :
    snap M x j.val = snap M x (j.val+1) := by
  rw [scheduled M x (Nat.le_of_lt_succ j.isLt),e]
  rfl

def permit (a : Label V w) (G H : Dig V) (e : Address w) :=
  ∃ i j, e = (a.id i,a.id j) ∧ Adds G H i j
def trussSame (G H : Dig V) := ∀ i j, G i j → H i j → ∀ k,
  Cone.edgeAt G k i j ↔ Cone.edgeAt H k i j
abbrev atKey (j : Slot d) := key M j.val (Nat.le_of_lt_succ j.isLt)

variable (a : Names M w)
def coreLayout : Layout M w where
  Graph := Dig (Vertex (Site d))
  initial := graph (root M)
  image x i := graph (snap M x i)
  edge j := (a.vertex.id (atKey M j).val.1,a.vertex.id (atKey M j).val.2)
  mark := (a.vertex.id (sPort d),a.vertex.id (sPort d))
  legal := permit a.vertex
  same G H := ∀ i k, Cone.coreAt G k i ↔ Cone.coreAt H k i
  value G := Core G (sPort d)
  start _ := congrArg graph (Online.start M _ _)
  skip x j e := congrArg graph (idle M x j e)
  add x j e := ⟨_,_,rfl,(physical M x (Nat.le_of_lt_succ j.isLt) e).1⟩
  quiet _ h i _ := (allFrozen M _ _ i (i+1) (.inr h)).vertices
  flag _ := Online.flag M _ _ .core
  read _ := readFinal M _ _ .core

def triLayout : Layout M w where
  Graph := Dig (TriangleCap.Point (envelope M) 3)
  initial := triGraph M (root M)
  image x i := triGraph M (snap M x i)
  edge j := (a.triangle.id (TriangleCap.port _ _ (atKey M j).val.1),
    a.triangle.id (TriangleCap.port _ _ (atKey M j).val.2))
  mark := (a.triangle.id (TriangleCap.hub _ _),a.triangle.id (TriangleCap.port _ _ (sPort d)))
  legal := permit a.triangle
  same := trussSame
  value G := Cone.edgeAt G 3 (TriangleCap.hub _ _) (TriangleCap.port _ _ (sPort d))
  start _ := congrArg (triGraph M) (Online.start M _ _)
  skip x j e := congrArg (triGraph M) (idle M x j e)
  add x j e := ⟨_,_,rfl,(physical M x (Nat.le_of_lt_succ j.isLt) e).2.1⟩
  quiet _ h i _ := (allFrozen M _ _ i (i+1) (.inr h)).triangles
  flag _ := Online.flag M _ _ .triangle
  read _ := readFinal M _ _ .triangle

def biLayout : Layout M w where
  Graph := ButterflyBlock.Mat (ButterflyCap.Rows (directed M) 3) (ButterflyCap.Cols (directed M) 3)
  initial := biGraph M (root M)
  image x i := biGraph M (snap M x i)
  edge j := (a.row.id (ButterflyCap.row _ (atKey M j)),
    a.col.id (ButterflyCap.port _ _ (atKey M j).val.2))
  mark := (a.row.id (ButterflyCap.hub _ _),a.col.id (ButterflyCap.port _ _ (sPort d)))
  legal G H e := ∃ i j, e = (a.row.id i,a.col.id j) ∧ AddsCell G H i j
  same G H := ∀ i j, G i j → H i j → ∀ k,
    ButterflyBlock.atLevel G k i j ↔ ButterflyBlock.atLevel H k i j
  value G := ButterflyBlock.atLevel G 3 (ButterflyCap.hub _ _) (ButterflyCap.port _ _ (sPort d))
  start _ := congrArg (biGraph M) (Online.start M _ _)
  skip x j e := congrArg (biGraph M) (idle M x j e)
  add x j e := ⟨_,_,rfl,(physical M x (Nat.le_of_lt_succ j.isLt) e).2.2.1⟩
  quiet _ h i _ := (allFrozen M _ _ i (i+1) (.inr h)).butterflies
  flag _ := Online.flag M _ _ .butterfly
  read _ := readFinal M _ _ .butterfly

open TwoBirthHost in
def promise (G H : Dig V) :=
  (∀ k i, Cone.coreAt G k i ↔ k ≤ 4) ∧ (∀ k i, Cone.coreAt H k i ↔ k ≤ 4) ∧
  ∃ U V, U ≠ V ∧ (∀ Q, (Maximal H Q ∧ ¬Maximal G Q) ↔ Q = U ∨ Q = V) ∧
    (∀ Q, Maximal G Q → Maximal H Q)

theorem promised (x : InputBits d) (j : Slot d) (on : enabled x j.val = true) :
    promise (TwoBirthHost.physical M (vec x.1) (vec x.2) j.val)
      (TwoBirthHost.physical M (vec x.1) (vec x.2) (j.val+1)) := by
  refine ⟨TwoBirthHost.four _ _ _ _,TwoBirthHost.four _ _ _ _,?_⟩
  rcases TwoBirthHost.actual M (vec x.1) (vec x.2) j.val with eq|⟨e,_,h⟩
  · have add := (physical M x (Nat.le_of_lt_succ j.isLt) on).2.2.2
    exfalso
    apply add.1
    rw [show TwoBirthHost.host (directed M) (graph (snap M x j.val)) = _ from eq]
    exact (add.2 _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  · exact ⟨_,_,h⟩

abbrev twoGraph (D : Dig (Site d)) := TwoBirthHost.host (directed M) (graph D)

open TwoBirthHost in
def twoLayout : Layout M w where
  Graph := Dig (Node (directed M))
  initial := twoGraph M (root M)
  image x i := twoGraph M (snap M x i)
  edge j := (a.two.id (l (atKey M j)),a.two.id (r (atKey M j)))
  mark := (a.two.id (hub _),a.two.id (port _ (sPort d)))
  legal G H e := permit a.two G H e ∧ promise G H
  same := trussSame
  value G := Cone.edgeAt G 3 (hub _) (port _ (sPort d))
  start _ := congrArg (twoGraph M) (Online.start M _ _)
  skip x j e := congrArg (twoGraph M) (idle M x j e)
  add x j e := ⟨⟨_,_,rfl,(WordRAM.physical M x (Nat.le_of_lt_succ j.isLt) e).2.2.2⟩,promised M x j e⟩
  quiet _ h i _ := frozen M _ _ i (i+1) (.inr h)
  flag _ := TwoBirthHost.flag M _ _
  read _ := (answerAt M _ _ _).trans (answers M _ _).1
end WordRAM
