import CubeTerminal

open ChainDepth
namespace CubeDepth

variable {X : Type} [Board X] {f g : X → Bool} {n d : Nat}

theorem combineAux (b : Bool) (h : easy g n) (S : X → Prop) (p : plan f d S) :
    plan (fun z => op b (f z) (g z)) (n+d) S := by
  induction d generalizing S with
  | zero =>
    obtain ⟨c,e⟩ := p
    have k : easy (fun z => op b c (g z)) n := by
      cases b <;> cases c <;> simp [op] <;> first | exact flat _ _ | exact h
    exact restrictPlan k ident (fun _ _ => trivial) (fun x m => by rw [e x m])
  | succ d ih =>
    obtain ⟨q,t,c⟩ := p
    exact ⟨q,t,fun v => ih _ (c v)⟩

theorem combine (b : Bool) (p : easy f d) (h : easy g n) :
    easy (fun z => op b (f z) (g z)) (n+d) := combineAux b h _ p

abbrev Duo := Bool × Bool
abbrev Square := Duo × Duo
abbrev Block := Square × Six × Six

def pair (b : Bool) (p : Duo) := op b p.1 p.2
def orient (b : Bool) (z : Square) : Square :=
  if b then ((z.1.1,z.2.1),(z.1.2,z.2.2)) else z
def args (b : Bool) (z : Block) : Six × Square :=
  (if b then z.2.2 else z.2.1,orient b z.1)

-- With b=false the two controls enable rows. With b=true use the dual on columns.
def line (b i j u v : Bool) :=
  op b i (op b u (op (!b) j v))

def select (b : Bool) (s : Six × Square) :=
  let i := s.1.1
  let j := s.1.2.1
  let p := pair b (s.1.2.2.1,s.1.2.2.2.1)
  let q := pair b s.1.2.2.2.2
  op (!b) (line b i j (pair b s.2.1) p) (line b j i (pair b s.2.2) q)

def guardBit (b : Bool) (z : Block) := select b (args b z)

theorem argsQ (b : Bool) : mapQ (args b) := by
  cases b
  · exact pairQ (compQ sndQ fstQ) fstQ
  exact pairQ (compQ sndQ sndQ) (compQ fstQ
    (pairQ (pairQ (compQ fstQ fstQ) (compQ sndQ fstQ))
      (pairQ (compQ fstQ sndQ) (compQ sndQ sndQ))))

theorem duoEasy (b : Bool) {r : X → Duo} (t : mapQ r) :
    easy (fun z => pair b (r z)) 2 :=
  combine b (single (t _ (fstQ _ bit))) (single (t _ (sndQ _ bit)))

theorem selectEasy (b : Bool) : easy (select b) 6 := by
  apply liftE (m := fun z : Six × Square =>
    (z.1.1,z.1.2.1,((z.1.2.2.1,z.1.2.2.2.1),z.1.2.2.2.2),z.2)) (g := fun z =>
      op (!b) (line b z.1 z.2.1 (pair b z.2.2.2.1) (pair b z.2.2.1.1))
        (line b z.2.1 z.1 (pair b z.2.2.2.2) (pair b z.2.2.1.2))) _
      (pairQ (compQ fstQ fstQ) (pairQ (compQ (compQ fstQ sndQ) fstQ)
        (pairQ (compQ (compQ (compQ fstQ sndQ) sndQ)
          (pairQ (pairQ fstQ (compQ sndQ fstQ)) (compQ sndQ sndQ))) sndQ))) (fun _ => rfl)
  apply chooseBit
  intro i
  apply chooseBit
  intro j
  have both (u : Bool) := combine (!u)
    (duoEasy u (X := Square × Square) (compQ sndQ fstQ)) (duoEasy u (compQ sndQ sndQ))
  have left (u : Bool) := combine u
    (duoEasy u (X := Square × Square) (compQ sndQ fstQ)) (duoEasy u (compQ fstQ fstQ))
  have right (u : Bool) := combine u
    (duoEasy u (X := Square × Square) (compQ sndQ sndQ)) (duoEasy u (compQ fstQ sndQ))
  cases b <;> cases i <;> cases j <;> simp [line,op]
  · exact flat false _
  · simpa [op] using right false
  · simpa [op] using left false
  · simpa [op] using both false
  · simpa [op] using both true
  · simpa [op] using left true
  · simpa [op] using right true
  · exact flat true _

theorem guardEasy (b : Bool) : easy (guardBit b) 6 :=
  liftE (selectEasy b) (argsQ b) (fun _ => rfl)

theorem opUp (s : Bool) {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) :
    op s a c ≤ op s b d := by
  cases s
  · exact andUp h k
  exact orUp h k

theorem pairUp (s : Bool) {a b : Duo} (h : a ≤ b) : pair s a ≤ pair s b :=
  opUp s h.1 h.2

theorem guardUp (b : Bool) {x y : Block} (h : x ≤ y) : guardBit b x ≤ guardBit b y := by
  have t : args b x ≤ args b y := by
    cases b
    · exact ⟨h.2.1,h.1⟩
    exact ⟨h.2.2,⟨h.1.1.1,h.1.2.1⟩,h.1.1.2,h.1.2.2⟩
  have e := t.1
  exact opUp (!b)
    (opUp b e.1 (opUp b (pairUp b t.2.1) (opUp (!b) e.2.1
      (opUp b e.2.2.1 e.2.2.2.1))))
    (opUp b e.2.1 (opUp b (pairUp b t.2.2) (opUp (!b) e.1
      (pairUp b e.2.2.2.2))))

theorem order (x : Block) : guardBit false x ≤ guardBit true x := by
  have row (s : Six) (z : Square) :
      select false (s,z) ≤ (pair false z.1 || pair false z.2) := by
    rcases s with ⟨a,b,c,d,e,f⟩
    rcases z with ⟨⟨i,j⟩,k,l⟩
    decide +revert
  have col (s : Six) (z : Square) :
      (pair false z.1 || pair false z.2) ≤ select true (s,orient true z) := by
    rcases s with ⟨a,b,c,d,e,f⟩
    rcases z with ⟨⟨i,j⟩,k,l⟩
    decide +revert
  exact Bool.le_trans (row x.2.1 x.1) (col x.2.2 x.1)

end CubeDepth
