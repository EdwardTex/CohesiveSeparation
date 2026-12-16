import QuotaBirth

namespace ProbeIndex
open QuotaBirth
variable {I J R : Type} {a b : I → Nat}

inductive Formula (I J : Type) where
  | input (j : J)
  | low (i : I) (side : Bool)
  | both (u v : Formula I J)
  | either (u v : Formula I J)

def read (a b : I → Nat) (X : J → Prop) : Formula I J → Prop
  | .input j => X j ∨ loose a b
  | .low i false => a i = 1
  | .low i true => b i = 1
  | .both u v => read a b X u ∧ read a b X v
  | .either u v => read a b X u ∨ read a b X v

def evalAt (z : I → Prop) (X : J → Prop) : Formula I J → Prop
  | .input j => X j
  | .low i false => ¬z i
  | .low i true => z i
  | .both u v => evalAt z X u ∧ evalAt z X v
  | .either u v => evalAt z X u ∨ evalAt z X v

theorem exactCode (p : valid a b) (n : ¬loose a b)
    (X : J → Prop) (f : Formula I J) :
    read a b X f ↔ evalAt (fun i => a i = 2) X f := by
  induction f with
  | input => simp [read,evalAt,n]
  | low i side =>
    have := encode p n i
    cases side <;> simp only [read,evalAt] <;> omega
  | both _ _ l r => simp only [read,evalAt,l,r]
  | either _ _ l r => simp only [read,evalAt,l,r]

theorem slack (s : loose a b) (X Y : J → Prop) (f : Formula I J) :
    read a b X f ↔ read a b Y f := by
  induction f with
  | input => simp [read,s]
  | low _ v => cases v <;> rfl
  | both _ _ l r => simp only [read,l,r]
  | either _ _ l r => simp only [read,l,r]

theorem change (X : J → Prop) (f : Formula I J)
    (zero : ∀ z, ¬evalAt z (fun _ => False) f) :
    (valid a b ∧ read a b X f ∧ ¬read a b (fun _ => False) f) ↔
    valid a b ∧ ¬loose a b ∧ evalAt (fun i => a i = 2) X f := by
  constructor
  · rintro ⟨p,m,h⟩
    have n : ¬loose a b := fun s => h ((slack s X _ f).mp m)
    exact ⟨p,n,(exactCode p n X f).mp m⟩
  · rintro ⟨p,n,h⟩
    exact ⟨p,(exactCode p n X f).mpr h,fun m => zero _ ((exactCode p n _ f).mp m)⟩

-- Double rails may create extra acceptances. It suffices that any active
-- mask contains one complete word, even if a different column accepts it.
theorem matrix (M : R → I → Prop) (A : R → Prop) (f : J → R → Prop)
    (word : I → J) (full : ∀ y, ∃ r, M r y)
    (exactWord : ∀ y r, f (word y) r ↔ M r y)
    (refineMask : ∀ X r, f X r → ∃ y, ∀ s, M s y → f X s) :
    (∀ y, ∃ r, A r ∧ M r y) ↔
    ∀ X, (∃ r, f X r) → ∃ r, A r ∧ f X r := by
  constructor
  · rintro p X ⟨w,m⟩
    obtain ⟨y,h⟩ := refineMask X w m
    obtain ⟨r,a,t⟩ := p y
    exact ⟨r,a,h r t⟩
  · intro p y
    obtain ⟨w,t⟩ := full y
    obtain ⟨r,a,m⟩ := p (word y) ⟨w,(exactWord y w).mpr t⟩
    exact ⟨r,a,(exactWord y r).mp m⟩

end ProbeIndex
