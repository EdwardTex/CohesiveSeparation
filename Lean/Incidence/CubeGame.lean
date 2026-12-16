import CubeChoice

open ChainDepth

namespace CubeDepth

def seedBlock : Block := (((false,false),(false,false)), fill false, fill false)

variable {X Y A : Type} [Board X] [LE X] [Board Y] [LE Y] {n : Nat}
variable (m : Model X A n) (sp : Spare Y (n+8))

def pick (h : ChainDepth.Grid A) (a b x : Bool) := if a || b then h a x else m.blank
def normal (h : ChainDepth.Grid A) (a b : Bool) := move (fun x => m.eval (pick m h a b x))
def run (h : ChainDepth.Grid A) := route (normal m h) sp.val
def win (h : ChainDepth.Grid A) := ∃ a, ∀ x, m.won (h a x)

def reset (z : Round X) : Round X := (z.1,z.2.1,m.erase z.2.2)
def clean (z : Play (Round X) Y) : Play (Round X) Y :=
  (z.1,z.2.1,z.2.2.1,reset m z.2.2.2.1,z.2.2.2.2)
def neutral := move (fun _ (x : X) => m.eval m.blank (m.erase x))

theorem resetQ : mapQ (reset m) :=
  pairQ fstQ (pairQ (compQ sndQ fstQ) (compQ (compQ sndQ sndQ) m.project))

omit [LE Y] in
theorem cleanQ : mapQ (clean (Y := Y) m) :=
  pairQ fstQ (pairQ (compQ sndQ fstQ)
    (compQ (compQ sndQ sndQ) (pairQ fstQ (compQ sndQ (pairQ (compQ fstQ (resetQ m)) sndQ)))))

theorem erased (h : ChainDepth.Grid A) (a b : Bool) (z : Round X) :
    normal m h a b (reset m z) = neutral m z := by
  unfold normal neutral move reset
  simp only [m.same]

theorem hidden (h : Bool → ChainDepth.Grid A) (a b : Bool) :
    easy (fun z : Bool × Round X => normal m (h z.1) a b z.2) (n+9) :=
  liftE (moveEasy (h := fun x (z : Bool × X) => m.eval (pick m (h z.1) a b x) z.2)
    (fun x => m.extra (fun e => pick m (h e) a b x)))
    (pairQ (compQ sndQ fstQ) (pairQ (compQ (compQ sndQ sndQ) fstQ)
      (pairQ fstQ (compQ (compQ sndQ sndQ) sndQ)))) (fun _ => rfl)

theorem carry (h : Bool → ChainDepth.Grid A) :
    easy (fun z : Bool × Play (Round X) Y => run m sp (h z.1) z.2) (n+17) := by
  have e := simplePlan (f := fun a b (z : Bool × Round X) => normal m (h z.1) a b z.2)
    (hidden m h) (padE sp.fast (Nat.le_succ _))
  exact liftE e
    (pairQ (compQ sndQ fstQ) (pairQ (compQ (compQ sndQ sndQ) fstQ)
      (pairQ (compQ (compQ (compQ sndQ sndQ) sndQ) fstQ)
        (pairQ (pairQ fstQ (compQ (compQ (compQ (compQ sndQ sndQ) sndQ) sndQ) fstQ))
          (compQ (compQ (compQ (compQ sndQ sndQ) sndQ) sndQ) sndQ))))) (fun _ => rfl)

theorem saved (h : ChainDepth.Grid A) (a b : Bool → Bool) :
    easy (fun z : Bool × Round X => normal m h (a z.1) (b z.1) z.2) (n+9) :=
  liftE (moveEasy (h := fun x (z : Bool × X) => m.eval (pick m h (a z.1) (b z.1) x) z.2)
    (fun x => m.extra (fun e => pick m h (a e) (b e) x)))
    (pairQ (compQ sndQ fstQ) (pairQ (compQ (compQ sndQ sndQ) fstQ)
      (pairQ fstQ (compQ (compQ sndQ sndQ) sndQ)))) (fun _ => rfl)

theorem winning (h : ChainDepth.Grid A) (w : win m h) : easy (run m sp h) (n+16) := by
  rcases w with ⟨a,w⟩
  cases a
  · apply reversePlan (f := normal m h)
    apply strategy (f := fun a b => normal m h b a) _ (saved m h id (fun _ => false)) sp.fast
    exact moveEasy (h := m.eval ∘ h false) (fun x => m.yes _ (w x))
  · apply strategy (f := normal m h) _ (saved m h (fun _ => false) id) sp.fast
    exact moveEasy (h := m.eval ∘ h true) (fun x => m.yes _ (w x))

theorem losing (x : X) (y : Y) (h : ChainDepth.Grid A) (w : ¬ win m h) :
    hard (run m sp h) (n+17) := by
  have bad (a : Bool) : ∃ t, ¬ m.won (h a t) :=
    Classical.byContradiction fun c => w ⟨a,fun t => Classical.byContradiction fun u => c ⟨t,u⟩⟩
  apply routeHard (h := neutral m) (moveHard false m.onH)
    (resetQ m) (erased m h) sp.slow (false,seedBlock,x) y
  · obtain ⟨t,p⟩ := bad true
    exact moveHard (h := m.eval ∘ h true) t (m.no _ p)
  · obtain ⟨t,p⟩ := bad false
    exact moveHard (h := m.eval ∘ h false) t (m.no _ p)

theorem rises (h k : ChainDepth.Grid A) (le : h = (fun _ _ => m.blank) ∨ h = k)
    (u v : Play (Round X) Y) (uv : u ≤ v) : run m sp h u ≤ run m sp k v := by
  rcases u with ⟨a,b,t,⟨x,r,l⟩,y⟩
  rcases v with ⟨c,d,s,⟨w,j,i⟩,z⟩
  have e : a ≤ c ∧ b ≤ d ∧ t ≤ s ∧ (x ≤ w ∧ r ≤ j ∧ l ≤ i) ∧ y ≤ z := uv
  apply switchUp (andUp e.1 e.2.1) e.2.2.1 _ (fun _ _ => sp.mono _ _ e.2.2.2.2)
  intro ab cd
  have q (f : Bool) : pick m h a b f = m.blank ∨ pick m h a b f = pick m k c d f := by
    rcases le with rfl|rfl
    · left; simp [pick]
    have ac := e.1
    have bd := e.2.1
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
  have p := e.2.2.2.1
  exact switchUp p.1 p.2.1 (fun _ _ => m.mono _ _ (q false) _ _ p.2.2)
    (fun _ _ => m.mono _ _ (q true) _ _ p.2.2)

def step (x : X) (y : Y) : Model (Play (Round X) Y) (ChainDepth.Grid A) (n+15) where
  blank := fun _ _ => m.blank
  won := win m
  lose := fun ⟨_,p⟩ => m.lose (p false)
  eval := run m sp
  mono := rises m sp
  erase := clean m
  project := cleanQ m
  same h z := by simp only [run,route,clean,erased]
  onE := by
    simp only [run,route,clean,erased]
    exact simplePlan (f := fun _ _ => neutral m) (fun _ _ => moveEasy (fun _ => m.onE)) sp.fast
  onH := by
    simp only [run,route,clean,erased]
    exact fixedHard (g := sp.val) (h := neutral m) (f := fun _ _ => neutral m)
      (moveHard false m.onH) ident (fun _ _ _ => rfl) y
  extra := carry m sp
  yes := winning m sp
  no := losing m sp x y


def game : (i : Nat) → Game (5+15*i)
  | 0 => ⟨End,Bool,inferInstance,inferInstance,(false,fill false),base⟩
  | i+1 => by
    rw [Nat.mul_succ,← Nat.add_assoc]
    let g := game i
    let s := supply (5+15*i+7)
    letI := g.board
    letI := g.ord
    letI := s.board
    letI := s.ord
    exact ⟨Play (Round g.X) s.Y,Grid g.A,inferInstance,inferInstance,
      (false,false,seedBlock,(false,seedBlock,g.seed),s.seed),step g.model s.spare g.seed s.seed⟩

theorem depth (i : Nat) (a : (game i).A) :
    let g := game i
    letI := g.board
    letI := g.ord
    hard (g.model.eval a) (5+15*i+1) ∧ easy (g.model.eval a) (5+15*i+2) ∧
      (easy (g.model.eval a) (5+15*i+1) ↔ g.model.won a) := by
  letI := (game i).board
  letI := (game i).ord
  exact ⟨baseline (game i).model a,bounded (game i).model a,exactBudget (game i).model a⟩

end CubeDepth
