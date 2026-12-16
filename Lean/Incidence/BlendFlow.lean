import BlendPairs

namespace BlendFlow
open BlendPairs

structure Net (X W : Type) where
  src : W → X
  dst : W → X
  side : W → Bool
  enabled : W → Prop
  free : X → Bool → Prop

variable {X W : Type} (g : Net X W)

def ask (x : X) (s : Bool) (l : X → Prop) :=
  g.free x s ∨ ∃ w, g.src w = x ∧ g.side w = s ∧ g.enabled w ∧ l (g.dst w)

def valid (l : X → Prop) := ∀ x, l x → ∀ s, ask g x s l

def paid (x : X) (s : Bool) (r : W → Prop) :=
  g.free x s ∨ ∃ w, g.src w = x ∧ g.side w = s ∧ r w

-- Ports 0,1 and 2,3 carry the demands. Returns use 0,2.
def boxes (l : X → Prop) (r : W → Prop) :=
  (∀ x, l x → ∀ i : Fin 4, meets 0 1 2 3 i
    (paid g x false r) (paid g x true r) (∃ w, g.dst w = x ∧ r w)) ∧
  (∀ w, r w → g.enabled w ∧ ∀ i : Fin 4,
    (l (g.src w) ∧ avoids 0 1 i) ∨ (l (g.dst w) ∧ avoids 2 3 i))

def both (l : X → Prop) (w : W) := g.enabled w ∧ l (g.src w) ∧ l (g.dst w)

theorem endpoints {l : X → Prop} {r : W → Prop} (ok : boxes g l r)
    (w : W) (h : r w) : both g l w := by
  obtain ⟨a,b⟩ := ok.2 w h
  exact ⟨a,(wire (0 : Fin 4) 1 2 3 (by decide) (by decide)
    (by decide) (by decide) _ _).mp b⟩

theorem project {l : X → Prop} {r : W → Prop} (ok : boxes g l r) : valid g l := by
  intro x h s
  have p := (gate (0 : Fin 4) 1 2 3 (by decide) (by decide)
    (by decide) (by decide) _ _ _).mp (ok.1 x h)
  have a : paid g x s r := by cases s; exact p.1; exact p.2
  rcases a with a|⟨w,i,j,k⟩
  · exact .inl a
  have b := endpoints g ok w k
  exact .inr ⟨w,i,j,b.1,b.2.2⟩

theorem extend {l : X → Prop} (v : valid g l) : boxes g l (both g l) := by
  constructor
  · intro x h
    have p (s : Bool) : paid g x s (both g l) := by
      rcases v x h s with a|⟨w,i,j,k,m⟩
      · exact .inl a
      exact .inr ⟨w,i,j,k,i.symm ▸ h,m⟩
    exact (gate (0 : Fin 4) 1 2 3 (by decide) (by decide)
      (by decide) (by decide) _ _ _).mpr ⟨p false,p true⟩
  · intro w h
    exact ⟨h.1,(wire (0 : Fin 4) 1 2 3 (by decide) (by decide)
      (by decide) (by decide) _ _).mpr h.2⟩

theorem greatest (x : X) :
    (∃ l r, boxes g l r ∧ l x) ↔ ∃ l, valid g l ∧ l x := by
  constructor
  · rintro ⟨l,r,h,a⟩
    exact ⟨l,project g h,a⟩
  · rintro ⟨l,v,h⟩
    exact ⟨l,both g l,extend g v,h⟩

end BlendFlow
