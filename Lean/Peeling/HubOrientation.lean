import ThreeHub

namespace ThreeHub
open SilentCore Cone TriangleBlock HubTruss Node
local notation "Hue" => Fin 3
variable {R B : Type} (s : Scheme R B) (sign : R → Bool)

def next (b i : Hue) : Bool := decide ((b.val + 1) % 3 = i.val)

/-- True points forward along an edge, false points backward. -/
def forward : Node R B → Node R B → Bool
  | .hub _, .row r | .row r, .box _ => sign r
  | .row r, .hub _ | .box _, .row r => !(sign r)
  | .box b, .hub i => next (s.slot b) i
  | .hub i, .box b => !(next (s.slot b) i)
  | _, _ => false

theorem oriented (x y : Node R B) (e : graph s x y) :
    forward s sign x y = !(forward s sign y x) := by
  cases x <;> cases y <;> simp [graph,forward] at *

/-- A triangle in an oriented graph is cyclic exactly when all three
    directions agree around it. Both orientations of a pair name one arc. -/
def cyclic (x y z : Node R B) :=
  (forward s sign x y == forward s sign y z) &&
  (forward s sign y z == forward s sign z x)

def mixed (x y : Node R B) :=
  ∃ D : Dig (Node R B), D x y ∧ (∀ v w, D v w → graph s v w) ∧
    ∀ v w, D v w → ∀ t : Bool, ∃ z, D v z ∧ D w z ∧ cyclic s sign v w z = t

theorem forget {x y} (p : mixed s sign x y) : live (graph s) x y := by
  obtain ⟨D,m,h,k⟩ := p
  refine ⟨D,m,h,?_⟩
  intro u v l
  obtain ⟨i,a,b,c⟩ := k u v l false
  obtain ⟨j,d,e,f⟩ := k u v l true
  exact ⟨l,two ⟨a,b⟩ ⟨d,e⟩ (by rintro rfl; rw [c] at f; contradiction)⟩

theorem rotate (r : R) (b : B) (i : Hue) :
    let t := (sign r == next (s.slot b) i)
    cyclic s sign (row r) (box b) (hub i) = t ∧ cyclic s sign (box b) (row r) (hub i) = t ∧
    cyclic s sign (row r) (hub i) (box b) = t ∧ cyclic s sign (hub i) (row r) (box b) = t ∧
    cyclic s sign (box b) (hub i) (row r) = t ∧ cyclic s sign (hub i) (box b) (row r) = t := by
  cases a : sign r <;> cases e : next (s.slot b) i <;> simp [cyclic,forward,a,e]

def balanced (X : R → Prop) :=
  ∀ r, X r → ready s r ∧
    ∀ b, uses s r b → ∀ u, ∃ t, X t ∧ uses s t b ∧ sign t = u

theorem closed {X} (h : balanced s sign X) :
    GateFamily.closed (uses s) (ready s) X := by
  intro r p
  refine ⟨(h r p).1,fun b m => ?_⟩
  obtain ⟨z,u,v,e⟩ := (h r p).2 b m (!(sign r))
  exact ⟨z,u,by rintro rfl; cases k : sign z <;> simp [k] at e,v⟩

theorem choose (i : Hue) (t : Bool) :
    (∃ j, i ≠ j ∧ next i j = t) ∧ (∃ j, j ≠ i ∧ next j i = t) := by
  have u : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases u with rfl|rfl|rfl <;> cases t <;> constructor
  all_goals first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ |
    exact ⟨2,by decide,by decide⟩

theorem select (u t : Bool) : (u == (u == t)) = t ∧ ((u == t) == u) = t := by
  cases u <;> cases t <;> decide

theorem orientLift {X} (h : balanced s sign X) {x y}
    (p : keep s X x y) : mixed s sign x y := by
  refine ⟨keep s X,p,fun _ _ u => present (expand s (closed s sign h) u),?_⟩
  intro v w l t
  cases v <;> cases w <;> simp only [keep] at l
  · rename_i i r
    obtain ⟨j,d,k⟩ := (choose i (sign r == t)).2
    refine ⟨box (s.col r j),⟨by rw [s.typed]; exact d,r,l,column s _ _⟩,⟨l,column s _ _⟩,?_⟩
    rw [(rotate s sign r _ _).2.2.2.1,s.typed,k,(select _ _).1]
  · rename_i i b
    obtain ⟨r,g,u⟩ := l.2
    obtain ⟨f,q,m,e⟩ := (h r g).2 b u (next (s.slot b) i == t)
    refine ⟨row f,q,⟨q,m⟩,?_⟩
    rw [(rotate s sign f _ _).2.2.2.2.2,e,(select _ _).2]
  · rename_i r i
    obtain ⟨j,d,k⟩ := (choose i (sign r == t)).2
    refine ⟨box (s.col r j),⟨l,column s _ _⟩,⟨by rw [s.typed]; exact d,r,l,column s _ _⟩,?_⟩
    rw [(rotate s sign r _ _).2.2.1,s.typed,k,(select _ _).1]
  · rename_i r b
    obtain ⟨i,d,k⟩ := (choose (s.slot b) (sign r == t)).1
    refine ⟨hub i,l.1,⟨d,r,l⟩,?_⟩
    rw [(rotate s sign r _ _).1,k,(select _ _).1]
  · rename_i b i
    obtain ⟨r,g,u⟩ := l.2
    obtain ⟨f,q,m,e⟩ := (h r g).2 b u (next (s.slot b) i == t)
    refine ⟨row f,⟨q,m⟩,q,?_⟩
    rw [(rotate s sign f _ _).2.2.2.2.1,e,(select _ _).2]
  · rename_i b r
    obtain ⟨i,d,k⟩ := (choose (s.slot b) (sign r == t)).1
    refine ⟨hub i,⟨d,r,l⟩,l.1,?_⟩
    rw [(rotate s sign r _ _).2.1,k,(select _ _).1]
end ThreeHub
