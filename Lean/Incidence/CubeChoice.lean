import CubeFocus

open ChainDepth
namespace CubeDepth
variable {X Y Z : Type} [Board X] [Board Y] [Board Z] {n d : Nat}

abbrev Round (X : Type) := Bool × Block × X

def move (h : Bool → X → Bool) (z : Round X) :=
  switch z.1 z.2.1 (h false z.2.2) (h true z.2.2)

theorem moveEasy {h : Bool → X → Bool} (p : ∀ b, easy (h b) n) :
    easy (move h) (n+7) := by
  apply chooseBit
  intro b
  cases b
  · exact combine false (liftE (guardEasy false) fstQ (fun _ => rfl)) (liftE (p false) sndQ (fun _ => rfl))
  exact combine true (liftE (guardEasy true) fstQ (fun _ => rfl)) (liftE (p true) sndQ (fun _ => rfl))

theorem moveHard {h : Bool → X → Bool} (b : Bool) (p : hard (h b) (n+1)) :
    hard (move h) (n+8) := by
  have cost := sum b (maskHard b) p
  rw [Nat.add_comm 6] at cost
  apply lower (prefixBit (!b) cost)
    (pairQ fstQ (pairQ (compQ (compQ sndQ fstQ) (focusQ b false)) (compQ sndQ sndQ)))
  rintro ⟨s,t,x⟩
  cases b <;> simp only [move,focusEq,↓reduceIte,Bool.false_eq_true]

abbrev Play (X Y : Type) := Bool × Bool × Block × X × Y

def route (f : Bool → Bool → X → Bool) (g : Y → Bool) (z : Play X Y) :=
  switch (z.1 && z.2.1) z.2.2.1 (f z.1 z.2.1 z.2.2.2.1) (g z.2.2.2.2)

variable {f : Bool → Bool → X → Bool} {g : Y → Bool}

theorem given (a b : Bool) (p : easy (f a b) n) (w : easy g n) :
    easy (fun z : Block × X × Y => route f g (a,b,z)) (n+6) := by
  unfold route
  simp only
  cases a && b
  · exact combine false (liftE (guardEasy false) fstQ (fun _ => rfl))
      (liftE p (compQ sndQ fstQ) (fun _ => rfl))
  exact combine true (liftE (guardEasy true) fstQ (fun _ => rfl))
    (liftE w (compQ sndQ sndQ) (fun _ => rfl))

theorem simplePlan (h : ∀ a b, easy (f a b) n) (w : easy g n) :
    easy (route f g) (n+8) :=
  chooseBit (fun a => chooseBit (fun b => given a b (h a b) w))

theorem reversePlan (p : easy (route (fun a b => f b a) g) n) :
    easy (route f g) n := by
  apply liftE p (pairQ (compQ sndQ fstQ) (pairQ fstQ (compQ sndQ sndQ)))
  rintro ⟨a,b,t,x,y⟩
  simp [route,Bool.and_comm]

theorem strategy (h : easy (f true false) n)
    (save : easy (fun z : Bool × X => f false z.1 z.2) (n+1)) (w : easy g n) :
    easy (route f g) (n+8) := by
  apply chooseBit
  intro a
  cases a
  · exact combine (d := 6) (n := n+1) false (liftE (guardEasy false) (compQ sndQ fstQ) (fun _ => rfl))
      (liftE (g := fun z : Bool × X => f false z.1 z.2) save (pairQ fstQ (compQ (compQ sndQ sndQ) fstQ)) (fun _ => rfl))
  apply chooseBit
  intro b
  cases b
  · exact given true false h w
  exact combine true (liftE (guardEasy true) fstQ (fun _ => rfl))
    (liftE w (compQ sndQ sndQ) (fun _ => rfl))

theorem residual {h : Z → Bool} {m : Z → X} (cost : hard h (n+1))
    (mp : mapQ m) (base : ∀ a b z, f a b (m z) = h z)
    (y : Y) (k : Bool) {q : Play X Y → Bool}
    (p : ∀ b, plan (route f g) d (fun x => allX x ∧ q x = b))
    (c : Bool) (fixedQ : ∀ a b u z, q (a,b,focus false k u,m z,y) = c) :
    n+9 ≤ d := by
  have H := sum (Y := Six × Z) (b := 6+n) true twoAnd (sum false (maskHard false) cost)
  have val := wasted p
    (pairQ (compQ fstQ fstQ) (pairQ (compQ fstQ sndQ)
      (pairQ (compQ (compQ sndQ fstQ) (focusQ false k))
        (pairQ (compQ (compQ sndQ sndQ) mp) (constQ y)))))
    (by rintro ⟨⟨a,b⟩,u,z⟩; simp [route,focusEq,base,op])
    (b := c) (fun _ => fixedQ _ _ _ _) H
  omega

theorem fallback (cost : hard g (n+1)) (x : X) (k : Bool) {q : Play X Y → Bool}
    (p : ∀ b, plan (route f g) d (fun z => allX z ∧ q z = b))
    (c : Bool) (fixedQ : ∀ a b u y, q (a,b,focus true k u,x,y) = c) :
    n+9 ≤ d := by
  have H := sum (Y := Six × Y) (b := 6+n) false twoAnd (sum true (maskHard true) cost)
  have val := wasted p
    (pairQ (compQ fstQ fstQ) (pairQ (compQ fstQ sndQ)
      (pairQ (compQ (compQ sndQ fstQ) (focusQ true k))
        (pairQ (constQ x) (compQ sndQ sndQ)))))
    (by rintro ⟨⟨a,b⟩,u,y⟩; simp [route,focusEq,op])
    (b := c) (fun _ => fixedQ _ _ _ _) H
  omega

theorem fixedHard {h : Z → Bool} {m : Z → X} (cost : hard h (n+1))
    (mp : mapQ m) (base : ∀ a b z, f a b (m z) = h z) (y : Y) :
    hard (route f g) (n+9) := by
  intro d p
  exact residual cost mp base y false (q := fun _ => false)
    (fun _ => restrictPlan p ident (fun _ u => u.1) (fun _ _ => rfl))
    false (fun _ _ _ _ => rfl)

theorem routeHard {h : Z → Bool} {m : Z → X} (cost : hard h (n+1))
    (mp : mapQ m) (base : ∀ a b z, f a b (m z) = h z)
    (other : hard g (n+1)) (x : X) (y : Y)
    (first : hard (f true false) (n+2)) (second : hard (f false true) (n+2)) :
    hard (route f g) (n+10) := by
  apply costs _ (by omega)
  intro q t d p
  rcases t with ⟨u,_,rfl⟩|⟨u,t,rfl⟩
  · have a := sum false (maskHard false) first
    rw [Nat.add_comm 6] at a
    exact wasted p
      (pairQ (constQ true) (pairQ fstQ (pairQ (compQ (compQ sndQ fstQ) (focusQ false false))
        (pairQ (compQ sndQ sndQ) (constQ y)))))
      (by rintro ⟨b,z,v⟩; cases b <;> simp [route,focusEq,op])
      (b := u true) (fun _ => rfl) (prefixBit true a)
  rcases t with ⟨v,_,rfl⟩|⟨v,t,rfl⟩
  · have a := sum false (maskHard false) second
    rw [Nat.add_comm 6] at a
    exact wasted p
      (pairQ fstQ (pairQ (constQ true) (pairQ (compQ (compQ sndQ fstQ) (focusQ false false))
        (pairQ (compQ sndQ sndQ) (constQ y)))))
      (by rintro ⟨a,z,v⟩; cases a <;> simp [route,focusEq,op])
      (b := v true) (fun _ => rfl) (prefixBit true a)
  rcases t with ⟨w,t,rfl⟩|⟨w,t,rfl⟩
  · obtain ⟨b,k,c,j⟩ := avoid t
    cases b
    · exact residual cost mp base y k p c (fun _ _ u _ => j u)
    exact fallback other x k p c (fun _ _ u _ => j u)
  rcases t with ⟨z,_,rfl⟩|⟨z,_,rfl⟩
  · exact fallback other x false p (z x) (fun _ _ _ _ => rfl)
  exact residual cost mp base y false p (z y) (fun _ _ _ _ => rfl)

end CubeDepth
