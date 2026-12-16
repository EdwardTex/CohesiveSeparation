import ChainDepth

namespace ChainDepth

inductive Tri where | zero | mid | top deriving DecidableEq

def lo : Tri → Bool | .zero => false | _ => true
def hi : Tri → Bool | .top => true | _ => false

instance : Board Tri where
  test q := q = lo ∨ q = hi ∨ ∃ b, q = fun _ => b
  fixed b := Or.inr (Or.inr ⟨b,rfl⟩)

theorem lowQ : test lo := Or.inl rfl
theorem highQ : test hi := Or.inr (Or.inl rfl)

def side (b z : Bool) : Tri :=
  if b then (if z then .mid else .zero) else (if z then .top else .mid)

theorem sideQ (b : Bool) : mapQ (side b) := by
  rintro _ (rfl|rfl|⟨u,rfl⟩)
  · cases b
    · exact Or.inr ⟨true,by funext z; cases z <;> rfl⟩
    exact Or.inl (by funext z; cases z <;> rfl)
  · cases b
    · exact Or.inl (by funext z; cases z <;> rfl)
    exact Or.inr ⟨false,by funext z; cases z <;> rfl⟩
  exact fixed u

def sw (b : Bool) (t : Tri) (u v : Bool) :=
  if b then lo t || v else hi t && u

theorem order (t : Tri) (u v : Bool) : sw false t u v ≤ sw true t u v := by
  cases t <;> cases u <;> cases v <;> decide

variable {X Y : Type} [Board X] [Board Y] {n : Nat} {f : X → Bool}

theorem chooseBit {g : Bool × X → Bool} (ok : ∀ b, easy (fun x => g (b,x)) n) :
    easy g (n+1) :=
  ask (h := fun b z => g (b,z.2)) (fstQ _ bit)
    (fun b => liftE (ok b) sndQ (fun _ => rfl)) (fun _ => rfl)

theorem askGate (pol : Bool) {q : X → Bool} (p : test q) (h : easy f n) :
    easy (fun x => op pol (q x) (f x)) (n+1) := by
  apply ask (h := fun b x => op pol b (f x)) p _ (fun _ => rfl)
  intro b
  cases pol <;> cases b <;> simp [op] <;> first | exact h | exact flat _ _

abbrev Stage (X : Type) := Bool × Tri × X

def gate (f : Bool → X → Bool) (z : Stage X) :=
  sw z.1 z.2.1 (f false z.2.2) (f true z.2.2)

theorem gateEasy {h : Bool → X → Bool} (p : ∀ b, easy (h b) n) :
    easy (gate h) (n+2) := by
  apply chooseBit
  intro b
  cases b
  · exact askGate false (fstQ _ highQ) (liftE (p false) sndQ (fun _ => rfl))
  exact askGate true (fstQ _ lowQ) (liftE (p true) sndQ (fun _ => rfl))

-- Keep the expensive branch. The selector bit and one threshold query
-- survive as two independent literal queries, even if both tails share inputs.
theorem gateHard {h : Bool → X → Bool} (b : Bool) (p : hard (h b) (n+1)) :
    hard (gate h) (n+3) := by
  apply lower (prefixBit (!b) (prefixBit b p))
    (pairQ fstQ (pairQ (compQ (compQ sndQ fstQ) (sideQ b)) (compQ sndQ sndQ)))
  rintro ⟨s,t,x⟩
  cases b <;> cases s <;> cases t <;> simp [gate,sw,side,lo,hi,op]

abbrev EndVars := Bool × Tri × Tri

def big (z : Tri × Tri) :=
  (hi z.1 && lo z.2) || (lo z.1 && hi z.2)

def finish (won : Bool) (z : EndVars) :=
  (z.1 && big z.2) || (won && hi z.2.1 && lo z.2.2)

theorem finishOrder (won : Bool) (z : Tri × Tri) :
    finish won (false,z) ≤ finish won (true,z) := by
  obtain ⟨x,y⟩ := z
  cases x <;> cases y <;> cases won <;> decide

theorem finishTrue (won : Bool) (z : Tri × Tri) : finish won (true,z) = big z := by
  obtain ⟨x,y⟩ := z
  cases x <;> cases y <;> cases won <;> rfl

theorem finishFalse (won : Bool) :
    easy (fun z : Tri × Tri => finish won (false,z)) 2 := by
  cases won
  · exact flat false 2
  exact askGate false (fstQ _ highQ) (liftE read (f := fun z : Tri × Tri => lo z.2)
    (fun q h => by
      rcases h with rfl|⟨_,rfl⟩
      · exact sndQ _ lowQ
      exact fixed _) (fun _ => rfl))

theorem single {q : X → Bool} (t : test q) : easy q 1 :=
  ⟨q,t,fun b => ⟨b,fun _ h => h.2⟩⟩

-- Query high(y), then either high(x) and low(y), or p and one threshold of x.
theorem finishWin : easy (finish true) 3 := by
  let h (b : Bool) (z : EndVars) := if b then
    (if z.1 then lo z.2.1 else hi z.2.1) else hi z.2.1 && lo z.2.2
  apply ask (h := h) (compQ sndQ sndQ _ highQ)
  · intro b
    cases b
    · exact askGate false (compQ sndQ fstQ _ highQ) (single (compQ sndQ sndQ _ lowQ))
    apply chooseBit
    intro b
    cases b
    · exact single (fstQ _ highQ)
    exact single (fstQ _ lowQ)
  rintro ⟨p,x,y⟩
  cases p <;> cases x <;> cases y <;> rfl

theorem bigEasy : easy big 3 :=
  liftE finishWin (pairQ (constQ true) ident) (fun z => (finishTrue true z).symm)

theorem bigHard : hard big 3 := by
  have a := prefixBit false one
  have o := prefixBit true one
  apply costs _ (by decide)
  rintro _ (⟨_,rfl|rfl|⟨c,rfl⟩,rfl⟩|⟨_,rfl|rfl|⟨c,rfl⟩,rfl⟩) n p
  · exact wasted p (pairQ (compQ fstQ (sideQ false)) (compQ sndQ (sideQ false)))
      (by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl)
      (b := true) (by rintro ⟨x,y⟩; cases x <;> rfl) o
  · exact wasted p (pairQ (compQ fstQ (sideQ true)) (compQ sndQ (sideQ false)))
      (by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl)
      (b := false) (by rintro ⟨x,y⟩; cases x <;> rfl) a
  · exact wasted p (pairQ (compQ fstQ (sideQ false)) (compQ sndQ (sideQ false)))
      (by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl) (b := c) (fun _ => rfl) o
  · exact wasted p (pairQ (compQ fstQ (sideQ false)) (compQ sndQ (sideQ false)))
      (by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl)
      (b := true) (by rintro ⟨x,y⟩; cases y <;> rfl) o
  · exact wasted p (pairQ (compQ fstQ (sideQ false)) (compQ sndQ (sideQ true)))
      (by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl)
      (b := false) (by rintro ⟨x,y⟩; cases y <;> rfl) a
  · exact wasted p (pairQ (compQ fstQ (sideQ false)) (compQ sndQ (sideQ false)))
      (by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl) (b := c) (fun _ => rfl) o

theorem finishLose : hard (finish false) 4 :=
  lower (prefixBit false bigHard) ident (by intro z; simp [finish,op])

end ChainDepth
