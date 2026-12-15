import HubTruss
import GateFamily

/- Three independent vertices meet every triangle. Each row has
   three columns, each column omits one of the three hubs. -/
namespace ThreeHub
open SilentCore Cone TriangleBlock HubTruss BlockTools
local notation "Hue" => Fin 3
variable {R B : Type}

structure Scheme (R B : Type) where
  slot : B → Hue
  col : R → Hue → B
  typed : ∀ r i, slot (col r i) = i
  on : R → Hue → Prop

inductive Node (R B : Type)
  | hub (i : Hue)
  | row (r : R)
  | box (b : B)

open Node
variable (s : Scheme R B) {r : R} {b : B} {i : Hue}

def uses (r : R) (b : B) := s.col r (s.slot b) = b
def ready (r : R) := ∀ i, s.on r i

def graph : Dig (Node R B)
  | .row r, .hub i | .hub i, .row r => s.on r i
  | .box b, .hub i | .hub i, .box b => s.slot b ≠ i
  | .row r, .box b | .box b, .row r => uses s r b
  | _, _ => False

theorem sym : Sym (graph s) := by
  rintro (_|_|_) (_|_|_) p <;> exact p

theorem simple : Simple (graph s) := by
  rintro (_|_|_) <;> exact id

theorem column (r : R) (i : Hue) : uses s r (s.col r i) := by
  unfold uses
  rw [s.typed]

theorem omitOne {P : Hue → Prop} (u : Many 2 P) (n : ∀ i, P i → i ≠ j)
    (q : i ≠ j) : P i := by
  obtain ⟨a,b,f,g,d⟩ := pair u
  have na := n _ f
  have nb := n _ g
  have : i = a ∨ i = b := by omega
  exact this.elim (fun e => e.symm ▸ f) (fun e => e.symm ▸ g)

theorem otherTwo (i : Hue) : ∃ j k : Hue, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  by_cases a : i = 0
  · exact ⟨1,2,by omega,by omega,by decide⟩
  by_cases b : i = 1
  · exact ⟨0,2,by omega,by omega,by decide⟩
  exact ⟨0,1,by omega,by omega,by decide⟩

theorem atBox (l : live (graph s) (row r) (box b)) (j : Hue) (v : j ≠ s.slot b) :
    live (graph s) (row r) (hub j) ∧ live (graph s) (box b) (hub j) := by
  let P := fun t => live (graph s) (row r) (hub t) ∧ live (graph s) (box b) (hub t)
  have m : Many 2 P := by
    obtain ⟨x,y,⟨a,c⟩,⟨d,e⟩,n⟩ := pair (support l)
    have u := present a
    have w := present c
    have p := present d
    have q := present e
    cases x <;> cases y <;> simp [graph] at u w p q
    exact two ⟨a,c⟩ ⟨d,e⟩ (fun h => n (congrArg hub h))
  apply omitOne m _ v
  intro t u e
  have k := present u.2
  exact k e.symm

theorem atHub (l : live (graph s) (row r) (hub i)) (j : Hue) (v : j ≠ i) :
    live (graph s) (row r) (box (s.col r j)) := by
  let P := fun t => t ≠ i ∧ live (graph s) (row r) (box (s.col r t))
  have m : Many 2 P := by
    obtain ⟨x,y,⟨a,c⟩,⟨d,e⟩,n⟩ := pair (support l)
    have u := present a
    have w := present c
    have p := present d
    have q := present e
    cases x <;> cases y <;> simp [graph,uses] at u w p q
    rename_i b z
    exact two (i:=s.slot b) (j:=s.slot z) ⟨w,by rw [u]; exact a⟩
      ⟨q,by rw [p]; exact d⟩ (fun h => n (congrArg box
        (u.symm.trans ((congrArg (s.col r) h).trans p))))
  exact (omitOne m (fun _ t => t.1) v).2

def lit (r : R) := ∃ i, live (graph s) (row r) (hub i)

theorem allHubs (f : lit s r) (j : Hue) : live (graph s) (row r) (hub j) := by
  obtain ⟨i,l⟩ := f
  obtain ⟨k,p,q⟩ : ∃ k : Hue, k ≠ i ∧ j ≠ k := by
    obtain ⟨t,u,m,n,e⟩ := otherTwo i
    by_cases a : j = t
    · exact ⟨u,n,a.symm ▸ e⟩
    exact ⟨t,m,a⟩
  exact (atBox s (atHub s l k p) j (by rw [s.typed]; exact q)).1

theorem allBoxes (f : lit s r) (u : uses s r b) :
    live (graph s) (row r) (box b) := by
  obtain ⟨i,_,n,_⟩ := otherTwo (s.slot b)
  have p := atHub s (allHubs s f i) (s.slot b) n.symm
  rwa [show s.col r (s.slot b) = b from u] at p

theorem second (l : live (graph s) (box b) (hub i)) (r : R) :
    ∃ t, lit s t ∧ t ≠ r ∧ uses s t b := by
  obtain ⟨x,y,⟨a,c⟩,⟨d,e⟩,n⟩ := pair (support l)
  have u := present a
  have w := present c
  have p := present d
  have q := present e
  cases x <;> cases y <;> simp [graph] at u w p q
  rename_i f g
  by_cases eq : f = r
  · subst f
    exact ⟨g,⟨i,flip (sym s) e⟩,fun h => n (congrArg Node.row h.symm),p⟩
  exact ⟨f,⟨i,flip (sym s) c⟩,eq,u⟩

theorem project : GateFamily.closed (uses s) (ready s) (lit s) := by
  intro r f
  refine ⟨fun i => present (allHubs s f i),?_⟩
  intro b j
  obtain ⟨i,_,p,_⟩ := otherTwo (s.slot b)
  exact second s (atBox s (allBoxes s f j) i p).2 r

def part (X : R → Prop) (b : B) := ∃ t, X t ∧ uses s t b
def keep (X : R → Prop) : Dig (Node R B)
  | .row r, .hub _ | .hub _, .row r => X r
  | .box b, .hub i | .hub i, .box b => s.slot b ≠ i ∧ part s X b
  | .row r, .box b | .box b, .row r => X r ∧ uses s r b
  | _, _ => False

variable {X : R → Prop}
theorem expand (g : GateFamily.closed (uses s) (ready s) X) {x y}
    (p : keep s X x y) : live (graph s) x y := by
  have rb (r : R) (b : B) (l : X r ∧ uses s r b) :
      Many 2 (fun z => keep s X (row r) z ∧ keep s X (box b) z) := by
    obtain ⟨i,j,u,v,w⟩ := otherTwo (s.slot b)
    exact two (i:=hub i) (j:=hub j) ⟨l.1,u.symm,r,l⟩ ⟨l.1,v.symm,r,l⟩
      (fun e => w (Node.hub.inj e))
  have rh (r : R) (i : Hue) (l : X r) :
      Many 2 (fun z => keep s X (row r) z ∧ keep s X (hub i) z) := by
    obtain ⟨j,k,u,v,w⟩ := otherTwo i
    have t (a : Hue) (d : a ≠ i) :
        keep s X (row r) (box (s.col r a)) ∧ keep s X (hub i) (box (s.col r a)) :=
      ⟨⟨l,column s _ _⟩,by rw [s.typed]; exact d,r,l,column s _ _⟩
    exact two (t j u) (t k v) (fun e => w (by
      simpa only [s.typed] using congrArg s.slot (Node.box.inj e)))
  have bh (b : B) (i : Hue) (l : part s X b) :
      Many 2 (fun z => keep s X (box b) z ∧ keep s X (hub i) z) := by
    obtain ⟨f,q,m⟩ := l
    obtain ⟨t,d,n,p⟩ := (g f q).2 b m
    exact two (i:=row t) (j:=row f) ⟨⟨d,p⟩,d⟩ ⟨⟨q,m⟩,q⟩ (fun e => n (Node.row.inj e))
  refine ⟨keep s X,p,?_,?_⟩
  · rintro (i|r|b) (j|t|c) h <;> simp only [keep,graph] at *
    all_goals first | exact h.elim | exact h.2 | exact h.1 | exact (g _ h).1 _
  intro v w u
  refine ⟨u,?_⟩
  cases v <;> cases w <;> simp only [keep] at u
  · exact mono (fun _ q => ⟨q.2,q.1⟩) (rh _ _ u)
  · exact mono (fun _ q => ⟨q.2,q.1⟩) (bh _ _ u.2)
  · exact rh _ _ u
  · exact rb _ _ u
  · exact bh _ _ u.2
  · exact mono (fun _ q => ⟨q.2,q.1⟩) (rb _ _ u)

theorem rowIff (r : R) (i : Hue) :
    live (graph s) (row r) (hub i) ↔ ∃ X, GateFamily.closed (uses s) (ready s) X ∧ X r :=
  ⟨fun l => ⟨_,project s,i,l⟩,fun ⟨_,g,m⟩ => expand s g m⟩

theorem quiet (off : ∀ X, GateFamily.closed (uses s) (ready s) X → ∀ t, ¬X t)
    (x y : Node R B) : ¬live (graph s) x y := by
  intro l
  have out (t : R) := off _ (project s) t
  have rb (t : R) (d : B) (q : live (graph s) (row t) (box d)) : False := by
    obtain ⟨j,_,p,_⟩ := otherTwo (s.slot d)
    exact out t ⟨_,(atBox s q j p).1⟩
  have bh (d : B) (j : Hue) (q : live (graph s) (box d) (hub j)) : False := by
    obtain ⟨v,_,⟨p,c⟩,_⟩ := pair (support q)
    have u := present p
    have w := present c
    cases v <;> simp [graph] at u w
    exact rb _ _ (flip (sym s) p)
  have a := present l
  cases x <;> cases y <;> simp [graph] at a
  · exact out _ ⟨_,flip (sym s) l⟩
  · exact bh _ _ (flip (sym s) l)
  · exact out _ ⟨_,l⟩
  · exact rb _ _ l
  · exact bh _ _ l
  exact rb _ _ (flip (sym s) l)

theorem decode {A C : Type} {owner : R → A} {ask : A → C → Prop}
    {src : C → A → Prop} (w : GateFamily.Layout (uses s) owner ask src)
    (r : R) (i : Hue) :
    live (graph s) (row r) (hub i) ↔ ∃ T, T (owner r) ∧
      GateFamily.stable ask src (GateFamily.ready owner (ready s)) T := by
  rw [rowIff]
  exact ⟨fun ⟨_,g,m⟩ => ⟨_,⟨_,rfl,m⟩,GateFamily.project w g⟩,
    fun ⟨_,m,g⟩ => ⟨_,GateFamily.expand w g,m⟩⟩
end ThreeHub
