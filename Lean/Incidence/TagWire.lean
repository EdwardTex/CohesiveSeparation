import TagCone

/- Each consumer asks for an input in each of two channels. One
   supplier can be routed to both. A wire has three directed stages
   even though the realizing edges are undirected. -/
namespace TagWire
open TagCone Cone
variable {A E V I K : Type}

structure Net (A E : Type) where
  src : E → A
  dst : E → A
  side : E → Bool
  on : A → Prop

def ready (N : Net A E) (P : E → Prop) (a : A) :=
  N.on a ∧ ∀ i, ∃ e, N.dst e = a ∧ N.side e = i ∧ P e

def wins (N : Net A E) (a : A) :=
  ∃ S : A → Prop, S a ∧ ∀ x, S x → ready N (fun e => S (N.src e)) x

structure State (A E : Type) where
  gate : A → Prop
  tail : E → Prop
  mid : E → Prop
  port : E → Prop

def sound (N : Net A E) (s : State A E) :=
  (∀ a, s.gate a → ready N s.port a) ∧
  (∀ e, s.port e → s.mid e) ∧ (∀ e, s.mid e → s.tail e) ∧
  (∀ e, s.tail e → s.gate (N.src e))

variable {N : Net A E} {s : State A E} {a : A}

theorem project (ok : sound N s) (m : s.gate a) : wins N a := by
  refine ⟨s.gate,m,fun x p => ⟨(ok.1 x p).1,fun i => ?_⟩⟩
  obtain ⟨e,d,j,q⟩ := (ok.1 x p).2 i
  exact ⟨e,d,j,ok.2.2.2 e (ok.2.2.1 e (ok.2.1 e q))⟩

theorem realize : wins N a ↔ ∃ s, sound N s ∧ s.gate a := by
  constructor
  · rintro ⟨S,m,h⟩
    let r := fun e => S (N.src e)
    exact ⟨⟨S,r,r,r⟩,⟨h,fun _ p => p,fun _ p => p,fun _ p => p⟩,m⟩
  rintro ⟨s,h,m⟩
  exact project h m

-- An exact test with a permanent supply of every tag except k.
-- The finite upper bound on the palette is not required.
theorem missing {P : V → Prop} {tag : V → K} {b : Nat} {k : K}
    (other : Many b (fun l => (∃ v, P v ∧ tag v = l) ∧ l ≠ k))
    (cap : ¬Many (b+1) (fun l => (∃ v, P v ∧ tag v = l) ∧ l ≠ k)) :
    Many (b+1) (fun l => ∃ v, P v ∧ tag v = l) ↔ ∃ v, P v ∧ tag v = k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact cap (BlockTools.mono (fun l u => ⟨u,fun e => n (e ▸ u)⟩) h)
  intro p
  apply BlockTools.mono _ (BlockTools.addOne k other (fun r => r.2 rfl))
  rintro l (rfl | h)
  · exact p
  exact h.1

end TagWire
