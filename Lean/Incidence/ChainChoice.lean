import ChainGuard

namespace ChainDepth

variable {X Y Z : Type} [Board X] [Board Y] [Board Z] {n d : Nat}

abbrev Choice (X Y : Type) := Bool × Bool × Tri × X × Y

def branch (f : Bool → Bool → X → Bool) (g : Y → Bool) (z : Choice X Y) :=
  sw (z.1 && z.2.1) z.2.2.1 (f z.1 z.2.1 z.2.2.2.1) (g z.2.2.2.2)

variable {f : Bool → Bool → X → Bool} {g : Y → Bool}

theorem known (a b : Bool) (p : easy (f a b) n) (w : easy g n) :
    easy (fun z : Tri × X × Y => branch f g (a,b,z)) (n+1) := by
  unfold branch
  simp only
  cases a && b
  · exact askGate false (fstQ _ highQ) (liftE p (compQ sndQ fstQ) (fun _ => rfl))
  exact askGate true (fstQ _ lowQ) (liftE w (compQ sndQ sndQ) (fun _ => rfl))

theorem basic (h : ∀ a b, easy (f a b) n) (w : easy g n) :
    easy (branch f g) (n+3) :=
  chooseBit (fun a => chooseBit (fun b => known a b (h a b) w))

theorem swapEasy (p : easy (branch (fun a b => f b a) g) n) :
    easy (branch f g) n := by
  apply liftE p (pairQ (compQ sndQ fstQ) (pairQ fstQ (compQ sndQ sndQ)))
  rintro ⟨a,b,t,x,y⟩
  simp [branch,Bool.and_comm]

theorem ordered (h : easy (f true false) n)
    (save : easy (fun z : Bool × X => f false z.1 z.2) (n+1)) (w : easy g n) :
    easy (branch f g) (n+3) := by
  apply chooseBit
  intro a
  cases a
  · exact askGate false (compQ sndQ fstQ _ highQ)
      (liftE save (pairQ fstQ (compQ (compQ sndQ sndQ) fstQ))
        (fun _ => rfl))
  apply chooseBit
  intro b
  cases b
  · exact known true false h w
  exact askGate true (fstQ _ lowQ) (liftE w (compQ sndQ sndQ) (fun _ => rfl))

theorem twoAnd : hard (fun z : Bool × Bool => z.1 && z.2) 2 := prefixBit false one

-- Restrict the threshold to {1,2}. Its lower test is constant. The dummy
-- disappears and the two choice bits remain in a full conjunction.
theorem normalCost {h : Z → Bool} {m : Z → X} (cost : hard h (n+1))
    (mp : mapQ m) (base : ∀ a b z, f a b (m z) = h z)
    (y : Y) {q : Choice X Y → Bool}
    (p : ∀ b, plan (branch f g) d (fun x => allX x ∧ q x = b))
    (c : Bool) (fixedQ : ∀ a b u z, q (a,b,side false u,m z,y) = c) :
    n+4 ≤ d := by
  have H := sum true twoAnd (prefixBit false cost)
  have val := wasted p
    (pairQ (compQ fstQ fstQ) (pairQ (compQ fstQ sndQ)
      (pairQ (compQ (compQ sndQ fstQ) (sideQ false))
        (pairQ (compQ (compQ sndQ sndQ) mp) (constQ y)))))
    (by rintro ⟨⟨a,b⟩,u,z⟩; cases a <;> cases b <;> cases u <;> simp [op,branch,sw,lo,hi,side,base])
    (b := c) (fun _ => fixedQ _ _ _ _) H
  omega

-- The opposite restriction removes *every* normal variable.
theorem dummyCost (cost : hard g (n+1)) (x : X) {q : Choice X Y → Bool}
    (p : ∀ b, plan (branch f g) d (fun z => allX z ∧ q z = b))
    (c : Bool) (fixedQ : ∀ a b u y, q (a,b,side true u,x,y) = c) :
    n+4 ≤ d := by
  have H := sum false twoAnd (prefixBit true cost)
  have val := wasted p
    (pairQ (compQ fstQ fstQ) (pairQ (compQ fstQ sndQ)
      (pairQ (compQ (compQ sndQ fstQ) (sideQ true))
        (pairQ (constQ x) (compQ sndQ sndQ)))))
    (by rintro ⟨⟨a,b⟩,u,y⟩; cases a <;> cases b <;> cases u <;> simp [op,branch,sw,lo,hi,side])
    (b := c) (fun _ => fixedQ _ _ _ _) H
  omega

theorem basicHard {h : Z → Bool} {m : Z → X} (cost : hard h (n+1))
    (mp : mapQ m) (base : ∀ a b z, f a b (m z) = h z) (y : Y) :
    hard (branch f g) (n+4) := by
  intro d p
  exact normalCost cost mp base y (q := fun _ => false)
    (fun _ => restrictPlan p ident (fun _ _ => trivial) (fun _ _ => rfl))
    false (fun _ _ _ _ => rfl)

-- Any first question except the two designated bits wastes the one unit
-- of slack. For a designated question the adversary replies true.
theorem branchHard {h : Z → Bool} {m : Z → X} (cost : hard h (n+1))
    (mp : mapQ m) (base : ∀ a b z, f a b (m z) = h z)
    (other : hard g (n+1)) (x : X) (y : Y)
    (first : hard (f true false) (n+2)) (second : hard (f false true) (n+2)) :
    hard (branch f g) (n+5) := by
  apply costs _ (by omega)
  intro q t d p
  rcases t with ⟨u,_,rfl⟩|⟨u,t,rfl⟩
  · exact wasted p
      (pairQ (constQ true) (pairQ fstQ (pairQ (compQ (compQ sndQ fstQ) (sideQ false))
        (pairQ (compQ sndQ sndQ) (constQ y)))))
      (by rintro ⟨b,z,v⟩; cases b <;> cases z <;> simp [op,branch,sw,lo,hi,side])
      (b := u true) (fun _ => rfl) (prefixBit true (prefixBit false first))
  rcases t with ⟨v,_,rfl⟩|⟨v,t,rfl⟩
  · exact wasted p
      (pairQ fstQ (pairQ (constQ true) (pairQ (compQ (compQ sndQ fstQ) (sideQ false))
        (pairQ (compQ sndQ sndQ) (constQ y)))))
      (by rintro ⟨b,z,w⟩; cases b <;> cases z <;> simp [op,branch,sw,lo,hi,side])
      (b := v true) (fun _ => rfl) (prefixBit true (prefixBit false second))
  rcases t with ⟨w,t,rfl⟩|⟨w,t,rfl⟩
  · rcases t with rfl|rfl|⟨c,rfl⟩
    · exact normalCost cost mp base y p true (by intros a b u z; cases u <;> rfl)
    · exact dummyCost other x p false (by intros a b u z; cases u <;> rfl)
    exact dummyCost other x p c (by intros; rfl)
  rcases t with ⟨z,_,rfl⟩|⟨z,_,rfl⟩
  · exact dummyCost other x p (z x) (by intros; rfl)
  exact normalCost cost mp base y p (z y) (by intros; rfl)

end ChainDepth
