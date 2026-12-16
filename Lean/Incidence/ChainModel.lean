import ChainChoice

namespace ChainDepth

scoped instance : LE Tri := ⟨fun a b => lo a ≤ lo b ∧ hi a ≤ hi b⟩
scoped instance {X Y : Type} [LE X] [LE Y] : LE (X × Y) :=
  ⟨fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2⟩

theorem andUp {a b x y : Bool} (h : a ≤ b) (k : x ≤ y) :
    (a && x) ≤ (b && y) := by decide +revert
theorem orUp {a b x y : Bool} (h : a ≤ b) (k : x ≤ y) :
    (a || x) ≤ (b || y) := by decide +revert

theorem switchRise {s t : Bool} {u v : Tri} {a b c d : Bool}
    (ctl : s ≤ t) (rail : u ≤ v)
    (l : s = false → t = false → a ≤ c)
    (r : s = true → t = true → b ≤ d) :
    sw s u a b ≤ sw t v c d := by
  cases s <;> cases t
  · exact andUp rail.2 (l rfl rfl)
  · have q : hi u ≤ lo v := by
      have k := rail.1
      cases u <;> cases v <;> revert k <;> decide
    have up : ∀ i j a d : Bool, i ≤ j → (i && a) ≤ (j || d) := by decide
    exact up _ _ _ _ q
  · contradiction
  · exact orUp rail.1 (r rfl rfl)

variable {X Y A : Type} [Board X] [LE X] [Board Y] [LE Y] {n : Nat}

-- n+1 is the baseline depth. The same hidden flag survives at every rank.
structure Model (X A : Type) [Board X] [LE X] (n : Nat) where
  blank : A
  won : A → Prop
  lose : ¬ won blank
  eval : A → X → Bool
  mono : ∀ a b, a = blank ∨ a = b → ∀ u v, u ≤ v → eval a u ≤ eval b v
  erase : X → X
  project : mapQ erase
  same : ∀ a x, eval a (erase x) = eval blank (erase x)
  onE : easy (fun x => eval blank (erase x)) (n+1)
  onH : hard (fun x => eval blank (erase x)) (n+1)
  extra : ∀ a : Bool → A, easy (fun z : Bool × X => eval (a z.1) z.2) (n+2)
  yes : ∀ a, won a → easy (eval a) (n+1)
  no : ∀ a, ¬ won a → hard (eval a) (n+2)

structure Spare (Y : Type) [Board Y] [LE Y] (d : Nat) where
  val : Y → Bool
  mono : ∀ u v, u ≤ v → val u ≤ val v
  fast : easy val d
  slow : hard val d

def endGame : Model EndVars Bool 2 where
  blank := false
  won b := b = true
  lose := by decide
  eval := finish
  mono := by
    rintro a b h ⟨p,x,y⟩ ⟨q,u,v⟩ e
    have k : (p ≤ q) ∧ (x ≤ u ∧ y ≤ v) := e

    simp only [finish,big]
    have ab : a ≤ b := by rcases h with rfl|rfl <;> simp
    exact orUp (andUp k.1 (orUp (andUp k.2.1.2 k.2.2.1) (andUp k.2.1.1 k.2.2.2)))
      (andUp (andUp ab k.2.1.2) k.2.2.1)
  erase z := (true,z.2)
  project := pairQ (constQ true) sndQ
  same a z := (finishTrue a z.2).trans (finishTrue false z.2).symm
  onE := liftE bigEasy sndQ (fun z => finishTrue false z.2)
  onH := lower bigHard (pairQ (constQ true) ident) (fun z => finishTrue false z)
  extra a := by
    apply ask (h := fun p (z : Bool × EndVars) => finish (a z.1) (p,z.2.2))
      (compQ sndQ fstQ _ bit) _ (fun _ => rfl)
    intro b
    cases b
    · exact chooseBit (fun t => liftE (finishFalse (a t)) sndQ (fun _ => rfl))
    · exact liftE bigEasy (compQ sndQ sndQ) (fun z => finishTrue (a z.1) z.2.2)
  yes := by rintro _ rfl; exact finishWin
  no := by rintro (_|_) h; exact finishLose; contradiction

def more (pad : Spare Y (n+1)) : Spare (Bool × Y) (n+2) where
  val z := z.1 || pad.val z.2
  mono u v m := by
    have f : ∀ a b x y : Bool, a ≤ b → x ≤ y → (a || x) ≤ (b || y) := by decide
    exact f _ _ _ _ m.1 (pad.mono _ _ m.2)
  fast := askGate true (fstQ _ bit) (liftE pad.fast sndQ (fun _ => rfl))
  slow := prefixBit true pad.slow

def tiny : Spare Bool 1 := ⟨id,fun _ _ h => h,read,one⟩

end ChainDepth
