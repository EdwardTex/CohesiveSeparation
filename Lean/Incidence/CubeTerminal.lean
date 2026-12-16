import CubeSix

open ChainDepth
namespace CubeDepth
variable {X : Type} [Board X]

abbrev Query (X : Type) [Board X] := {q : X → Bool // test q}

inductive Tree (X : Type) [Board X] where
  | leaf (b : Bool)
  | node (q : Query X) (l r : Tree X)

open Tree

def height : Tree X → Nat
  | leaf _ => 0
  | node _ l r => max (height l) (height r) + 1

def result : Tree X → X → Bool
  | leaf b, _ => b
  | node q l r, z => if q.val z then result r z else result l z

theorem execute (t : Tree X) : easy (result t) (height t) := by
  induction t with
  | leaf b => exact flat b 0
  | node q l r a b =>
    apply ask (h := fun v => if v then result r else result l) q.property
    · intro v
      cases v
      · exact padE a (Nat.le_max_left _ _)
      exact padE b (Nat.le_max_right _ _)
    intro x
    simp only [result]
    cases q.val x <;> rfl

abbrev End := Bool × Six

def terminal (w : Bool) (z : End) := (z.1 && six z.2) || (w && nine z.2)

def cheap : Tree (Six) :=
  let a := (⟨_, fstQ _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool))
  let b := (⟨_, (compQ sndQ fstQ) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool))
  let c := (⟨_, (compQ sndQ (compQ sndQ fstQ)) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool))
  let d := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool))
  let e := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ)))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool))
  let f := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ)))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool))
  (node a
    (node b
    (node c (leaf false)
    (node d (leaf false)
    (node f (leaf false) (leaf true))))
    (node d
    (node c (leaf false)
    (node e (leaf false) (leaf true)))
    (node e
    (node f (leaf false) (leaf true)) (leaf true))))
    (node c
    (node e
    (node b (leaf false)
    (node f (leaf false) (leaf true)))
    (node d
    (node f (leaf false) (leaf true)) (leaf true)))
    (node e
    (node f (leaf false) (leaf true)) (leaf true))))

def fast : Tree (Bool × Six) :=
  let g := (⟨_, fstQ _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  let a := (⟨_, (compQ sndQ fstQ) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  let b := (⟨_, (compQ sndQ (compQ sndQ fstQ)) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  let c := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  let d := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ)))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  let e := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  let f := (⟨_, (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ))))) _ bit⟩ : Query (Bool × Bool × Bool × Bool × Bool × Bool × Bool))
  (node b
    (node a
    (node c (leaf false)
    (node d (leaf false)
    (node f (leaf false) (leaf true))))
    (node c
    (node d
    (node e (leaf false)
    (node f (leaf false) (leaf true)))
    (node e (leaf false) (leaf true)))
    (node e
    (node f (leaf false) (leaf true)) (leaf true))))
    (node c
    (node d
    (node a (leaf false)
    (node f (leaf false) (leaf true)))
    (node e
    (node f (leaf false) (leaf true)) (leaf true)))
    (node d
    (node a
    (node e (leaf false) (leaf true))
    (node e
    (node f (leaf false) (leaf true)) (leaf true)))
    (node e
    (node f
    (node g (leaf false) (leaf true)) (leaf true)) (leaf true)))))

theorem nineEasy : easy nine 5 := by
  apply liftE (execute cheap) ident
  rintro ⟨a,b,c,d,e,f⟩
  decide +revert

theorem winEasy : easy (terminal true) 6 := by
  apply liftE (execute fast) ident
  rintro ⟨p,a,b,c,d,e,f⟩
  decide +revert

theorem forced (w : Bool) (x : Six) : terminal w (true,x) = six x := by
  simp only [terminal, six]
  generalize nine x = a
  generalize (x.2.1 && x.2.2.1 && x.2.2.2.1) = b
  cases a <;> cases b <;> cases w <;> rfl

theorem termRise {a b : Bool} (ab : a ≤ b) {x y : End} (h : x ≤ y) :
    terminal a x ≤ terminal b y := by
  have k := h.2
  have z : nine x.2 ≤ nine y.2 :=

      (orUp
      (orUp
      (orUp
      (orUp
      (orUp
      (orUp
      (orUp
      (orUp (andUp (andUp k.1 k.2.2.1) k.2.2.2.2.1) (andUp (andUp k.2.1 k.2.2.1) k.2.2.2.2.1)) (andUp (andUp k.1 k.2.2.2.1) k.2.2.2.2.1)) (andUp (andUp k.2.1 k.2.2.2.1) k.2.2.2.2.1)) (andUp (andUp k.1 k.2.1) k.2.2.2.2.2)) (andUp (andUp k.1 k.2.2.1) k.2.2.2.2.2)) (andUp (andUp k.2.1 k.2.2.2.1) k.2.2.2.2.2)) (andUp (andUp k.2.2.1 k.2.2.2.1) k.2.2.2.2.2)) (andUp (andUp k.1 k.2.2.2.2.1) k.2.2.2.2.2))
  exact orUp (andUp h.1 (orUp z (andUp (andUp k.2.1 k.2.2.1) k.2.2.2.1))) (andUp ab z)

def base : Model End Bool 5 where
  blank := false
  won b := b = true
  lose := by decide
  eval := terminal
  mono := by
    intro a b e x y h
    exact termRise (by rcases e with rfl|rfl <;> simp) h
  erase z := (true,z.2)
  project := pairQ (constQ true) sndQ
  same a z := (forced a z.2).trans (forced false z.2).symm
  onE := liftE winEasy (pairQ (constQ true) sndQ)
    (fun z => (forced false z.2).trans (forced true z.2).symm)
  onH := lower sixHard (pairQ (constQ true) ident) (fun z => forced false z)
  extra a := by
    apply ask (h := fun p (z : Bool × End) => terminal (a z.1) (p,z.2.2))
      (compQ sndQ fstQ _ bit) _ (fun _ => rfl)
    intro b
    cases b
    · apply chooseBit
      intro t
      change easy (fun z : End => terminal (a t) (false,z.2)) 5
      cases h : a t
      · simp only [terminal, Bool.false_and, Bool.or_false]
        exact flat false 5
      exact liftE nineEasy sndQ (by intro z; simp [terminal])
    exact liftE winEasy (pairQ (constQ true) (compQ sndQ sndQ))
      (fun z => (forced (a z.1) z.2.2).trans (forced true z.2.2).symm)
  yes := by rintro _ rfl; exact winEasy
  no := by
    rintro (_|_) h
    · exact lower (prefixBit false sixHard) ident (by intro z; simp [terminal,op])
    contradiction

end CubeDepth
