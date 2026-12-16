import ChainModel

namespace ChainDepth

abbrev Grid (A : Type) := Bool → Bool → A

variable {X Y A : Type} [Board X] [LE X] [Board Y] [LE Y] {n : Nat}
variable (m : Model X A n) (sp : Spare Y (n+3))

def pick (h : Grid A) (a b x : Bool) := if a || b then h a x else m.blank
def normal (h : Grid A) (a b : Bool) := gate (fun x => m.eval (pick m h a b x))
def run (h : Grid A) := branch (normal m h) sp.val
def win (h : Grid A) := ∃ a, ∀ x, m.won (h a x)

def reset (z : Stage X) : Stage X := (z.1,z.2.1,m.erase z.2.2)
def clean (z : Choice (Stage X) Y) : Choice (Stage X) Y :=
  (z.1,z.2.1,z.2.2.1,reset m z.2.2.2.1,z.2.2.2.2)
def neutral := gate (fun _ (x : X) => m.eval m.blank (m.erase x))

theorem resetQ : mapQ (reset m) :=
  pairQ fstQ (pairQ (compQ sndQ fstQ) (compQ (compQ sndQ sndQ) m.project))

omit [LE Y] in
theorem cleanQ : mapQ (clean (Y := Y) m) :=
  pairQ fstQ (pairQ (compQ sndQ fstQ)
    (compQ (compQ sndQ sndQ) (pairQ fstQ (compQ sndQ (pairQ (compQ fstQ (resetQ m)) sndQ)))))

theorem erased (h : Grid A) (a b : Bool) (z : Stage X) :
    normal m h a b (reset m z) = neutral m z := by
  unfold normal neutral gate reset
  simp only [m.same]

theorem hidden (h : Bool → Grid A) (a b : Bool) :
    easy (fun z : Bool × Stage X => normal m (h z.1) a b z.2) (n+4) :=
  liftE (gateEasy (h := fun x (z : Bool × X) => m.eval (pick m (h z.1) a b x) z.2)
    (fun x => m.extra (fun e => pick m (h e) a b x)))
    (pairQ (compQ sndQ fstQ) (pairQ (compQ (compQ sndQ sndQ) fstQ)
      (pairQ fstQ (compQ (compQ sndQ sndQ) sndQ)))) (fun _ => rfl)

theorem carry (h : Bool → Grid A) :
    easy (fun z : Bool × Choice (Stage X) Y => run m sp (h z.1) z.2) (n+7) := by
  have e := basic (f := fun a b (z : Bool × Stage X) => normal m (h z.1) a b z.2)
    (hidden m h) (padE sp.fast (Nat.le_succ _))
  exact liftE e
    (pairQ (compQ sndQ fstQ) (pairQ (compQ (compQ sndQ sndQ) fstQ)
      (pairQ (compQ (compQ (compQ sndQ sndQ) sndQ) fstQ)
        (pairQ (pairQ fstQ (compQ (compQ (compQ (compQ sndQ sndQ) sndQ) sndQ) fstQ))
          (compQ (compQ (compQ (compQ sndQ sndQ) sndQ) sndQ) sndQ))))) (fun _ => rfl)

theorem saved (h : Grid A) (a b : Bool → Bool) :
    easy (fun z : Bool × Stage X => normal m h (a z.1) (b z.1) z.2) (n+4) :=
  liftE (gateEasy (h := fun x (z : Bool × X) => m.eval (pick m h (a z.1) (b z.1) x) z.2)
    (fun x => m.extra (fun e => pick m h (a e) (b e) x)))
    (pairQ (compQ sndQ fstQ) (pairQ (compQ (compQ sndQ sndQ) fstQ)
      (pairQ fstQ (compQ (compQ sndQ sndQ) sndQ)))) (fun _ => rfl)

theorem winning (h : Grid A) (w : win m h) : easy (run m sp h) (n+6) := by
  rcases w with ⟨a,w⟩
  cases a
  · apply swapEasy (f := normal m h)
    apply ordered (f := fun a b => normal m h b a) _ (saved m h id (fun _ => false)) sp.fast
    exact gateEasy (h := m.eval ∘ h false) (fun x => m.yes _ (w x))
  · apply ordered (f := normal m h) _ (saved m h (fun _ => false) id) sp.fast
    exact gateEasy (h := m.eval ∘ h true) (fun x => m.yes _ (w x))

theorem losing (x : X) (y : Y) (h : Grid A) (w : ¬ win m h) :
    hard (run m sp h) (n+7) := by
  have bad (a : Bool) : ∃ t, ¬ m.won (h a t) :=
    Classical.byContradiction fun c => w ⟨a,fun t => Classical.byContradiction fun u => c ⟨t,u⟩⟩
  apply branchHard (h := neutral m) (gateHard false m.onH)
    (resetQ m) (erased m h) sp.slow (false,.zero,x) y
  · obtain ⟨t,p⟩ := bad true
    exact gateHard (h := m.eval ∘ h true) t (m.no _ p)
  · obtain ⟨t,p⟩ := bad false
    exact gateHard (h := m.eval ∘ h false) t (m.no _ p)


theorem rises (h k : Grid A) (le : h = (fun _ _ => m.blank) ∨ h = k)
    (u v : Choice (Stage X) Y) (uv : u ≤ v) : run m sp h u ≤ run m sp k v := by
  rcases u with ⟨a,b,t,⟨x,r,l⟩,y⟩
  rcases v with ⟨c,d,s,⟨w,j,i⟩,z⟩
  have e : a ≤ c ∧ b ≤ d ∧ t ≤ s ∧ (x ≤ w ∧ r ≤ j ∧ l ≤ i) ∧ y ≤ z := uv
  apply switchRise (andUp e.1 e.2.1) e.2.2.1 _ (fun _ _ => sp.mono _ _ e.2.2.2.2)
  intro ab cd
  have q (f : Bool) : pick m h a b f = m.blank ∨ pick m h a b f = pick m k c d f := by
    rcases le with rfl|rfl
    · left; simp [pick]
    have ac := e.1
    have bd := e.2.1
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
  have p := e.2.2.2.1
  exact switchRise p.1 p.2.1 (fun _ _ => m.mono _ _ (q false) _ _ p.2.2)
    (fun _ _ => m.mono _ _ (q true) _ _ p.2.2)

def step (x : X) (y : Y) : Model (Choice (Stage X) Y) (Grid A) (n+5) where
  blank := fun _ _ => m.blank
  won := win m
  lose := fun ⟨_,p⟩ => m.lose (p false)
  eval := run m sp
  mono := rises m sp
  erase := clean m
  project := cleanQ m
  same h z := by simp only [run,branch,clean,erased]
  onE := by
    simp only [run,branch,clean,erased]
    exact basic (f := fun _ _ => neutral m) (fun _ _ => gateEasy (fun _ => m.onE)) sp.fast
  onH := by
    simp only [run,branch,clean,erased]
    exact basicHard (g := sp.val) (h := neutral m) (f := fun _ _ => neutral m)
      (gateHard false m.onH) ident (fun _ _ _ => rfl) y
  extra := carry m sp
  yes := winning m sp
  no := losing m sp x y

theorem bounded (h : A) : easy (m.eval h) (n+2) :=
  liftE (m.extra (fun _ => h)) (pairQ (constQ false) ident) (fun _ => rfl)

theorem exactBudget (h : A) : easy (m.eval h) (n+1) ↔ m.won h :=
  ⟨fun p => Classical.byContradiction fun w => Nat.not_succ_le_self _ (m.no _ w _ p),m.yes h⟩


theorem baseline (h : A) : hard (m.eval h) (n+1) :=
  lower m.onH m.project (m.same h)

structure Supply (d : Nat) where
  Y : Type
  board : Board Y
  ord : LE Y
  seed : Y
  spare : @Spare Y board ord d

def supply : (i : Nat) → Supply (i+1)
  | 0 => ⟨Bool,inferInstance,inferInstance,false,tiny⟩
  | i+1 =>
    let s := supply i
    letI := s.board
    letI := s.ord
    ⟨Bool × s.Y,inferInstance,inferInstance,(false,s.seed),more s.spare⟩

structure Game (d : Nat) where
  X : Type
  A : Type
  board : Board X
  ord : LE X
  seed : X
  model : @Model X A board ord d

def game : (i : Nat) → Game (2+5*i)
  | 0 => ⟨EndVars,Bool,inferInstance,inferInstance,(false,.zero,.zero),endGame⟩
  | i+1 => by
    rw [Nat.mul_succ,← Nat.add_assoc]
    let g := game i
    let s := supply (2+5*i+2)
    letI := g.board
    letI := g.ord
    letI := s.board
    letI := s.ord
    exact ⟨Choice (Stage g.X) s.Y,Grid g.A,inferInstance,inferInstance,
      (false,false,.zero,(false,.zero,g.seed),s.seed),step g.model s.spare g.seed s.seed⟩

theorem depth (i : Nat) (a : (game i).A) :
    let g := game i
    letI := g.board
    letI := g.ord
    hard (g.model.eval a) (2+5*i+1) ∧ easy (g.model.eval a) (2+5*i+2) ∧
      (easy (g.model.eval a) (2+5*i+1) ↔ g.model.won a) := by
  letI := (game i).board
  letI := (game i).ord
  exact ⟨baseline (game i).model a,bounded (game i).model a,exactBudget (game i).model a⟩

end ChainDepth
