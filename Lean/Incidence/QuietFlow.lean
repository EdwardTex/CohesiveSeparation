import BlendFeedback

namespace QuietFlow
open BlendFlow BlendFeedback
variable {X W : Type}

-- A single direct terminal at a gate can pay its first demand. It may
-- be read only by that gate and cannot be active without the reader.
def circuit (g : Net X W) (bit : X → Prop) : Net X W :=
  {g with free := fun x s => g.free x s ∨ (s = false ∧ bit x)}

def physical (g : Net X W) (bit l : X → Prop) (r : W → Prop) (t : X → Prop) :=
  boxes (circuit g t) l r ∧ ∀ x, t x → bit x ∧ l x

variable (g : Net X W) (bit : X → Prop) {l t : X → Prop} {r : W → Prop}

theorem project (h : physical g bit l r t) : valid (circuit g bit) l := by
  intro x m s
  rcases BlendFlow.project _ h.1 _ m s with (a|⟨u,v⟩)|w
  · exact .inl (.inl a)
  · exact .inl (.inr ⟨u,(h.2 x v).1⟩)
  · exact .inr w

theorem extend (v : valid (circuit g bit) l) :
    physical g bit l (both g l) (fun x => bit x ∧ l x) := by
  refine ⟨BlendFlow.extend (circuit g (fun x => bit x ∧ l x)) ?_,fun _ h => h⟩
  intro x m s
  rcases v x m s with (a|⟨u,b⟩)|w
  · exact .inl (.inl a)
  · exact .inl (.inr ⟨u,b,m⟩)
  · exact .inr w

def anyLive (l : X → Prop) (r : W → Prop) (t : X → Prop) :=
  (∃ x, l x) ∨ (∃ w, r w) ∨ (∃ x, t x)

theorem reaches (root : X) (rank : X → Nat)
    (d : descends (circuit g bit) root rank) (h : physical g bit l r t)
    (u : anyLive l r t) : l root := by
  have step := feedback (circuit g bit) root d (project g bit h)
  rcases u with ⟨x,k⟩|⟨w,k⟩|⟨x,k⟩
  · exact step x k
  · exact step _ (endpoints _ h.1 w k).2.1
  · exact step _ (h.2 x k).2

theorem global (root : X) (rank : X → Nat)
    (d : descends (circuit g bit) root rank) :
    (∃ l r t, physical g bit l r t ∧ anyLive l r t) ↔
    ∃ l, valid (circuit g bit) l ∧ l root := by
  constructor
  · rintro ⟨l,r,t,h,u⟩
    exact ⟨l,project g bit h,reaches g bit root rank d h u⟩
  · rintro ⟨l,v,h⟩
    exact ⟨l,_,_,extend g bit v,.inl ⟨root,h⟩⟩

theorem enabledRoot (root : X) (rank : X → Nat)
    (d : descends (circuit g bit) root rank) (onBit : bit root) :
    (∃ l r t, physical g bit l r t ∧ t root) ↔
    ∃ l r t, physical g bit l r t ∧ anyLive l r t := by
  constructor
  · rintro ⟨l,r,t,h,k⟩
    exact ⟨l,r,t,h,Or.inr (Or.inr ⟨root,k⟩)⟩
  · intro h
    obtain ⟨l,v,k⟩ := (global g bit root rank d).mp h
    exact ⟨l,_,_,extend g bit v,onBit,k⟩

end QuietFlow
