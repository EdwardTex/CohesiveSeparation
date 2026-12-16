import StarObserved
namespace SoloWindow
open Cone StarObserved
variable {V : Type} {G : V → V → Prop} {k d : Nat} {x y : V}
variable {stamp : V → V → Bool}

def within (d : Nat) (s t : Bool) := d > 0 ∨ s = t

def slice (G : V → V → Prop) (stamp : V → V → Bool) (d : Nat) (s : Bool)
    (v w : V) := G v w ∧ within d s (stamp v w)

def event (G : V → V → Prop) (stamp : V → V → Bool) (d k : Nat) (x y : V) :=
  ∃ F : V → V → Prop, F x y ∧ (∀ v w, F v w → G v w) ∧
    (∀ v w, F v w → F w v) ∧
    ∀ v w, F v w → Many k (fun u => F v u ∧ within d (stamp v w) (stamp v u))

theorem sameClass {a b : Bool} (h : within d a b) (c : Bool) :
    within d a c ↔ within d b c := by
  rcases h with t | rfl
  · exact iff_of_true (Or.inl t) (Or.inl t)
  · exact Iff.rfl

theorem restrict (sym : ∀ i j, stamp i j = stamp j i) :
    event G stamp d k x y ↔ atTime (slice G stamp d (stamp x y)) k x y := by
  constructor
  · rintro ⟨F,m,f,r,p⟩
    refine ⟨slice F stamp d (stamp x y),⟨m,Or.inr rfl⟩,
      fun _ _ h => ⟨f _ _ h.1,h.2⟩,?_,?_⟩
    · intro v w h
      exact ⟨r _ _ h.1,by rw [sym w v]; exact h.2⟩
    · intro v w h
      exact BlockTools.mono (fun _ t => ⟨t.1,(sameClass h.2 _).mpr t.2⟩) (p v w h.1)
  · rintro ⟨F,m,f,r,p⟩
    refine ⟨F,m,fun _ _ h => (f _ _ h).1,r,?_⟩
    intro v w h
    exact BlockTools.mono (fun _ t => ⟨t,(sameClass (f v w h).2 _).mp (f _ _ t).2⟩) (p v w h)

theorem unionView (sym : ∀ i j, stamp i j = stamp j i) (pos : d > 0) :
    event G stamp d k x y ↔ atTime G k x y := by
  rw [restrict sym]
  have e : slice G stamp d (stamp x y) = G := by
    funext u v
    exact propext ⟨fun h => h.1,fun g => ⟨g,Or.inl pos⟩⟩
  rw [e]

theorem singleView (sym : ∀ i j, stamp i j = stamp j i) :
    event G stamp 0 k x y ↔ atTime (fun u v => G u v ∧ stamp x y = stamp u v) k x y := by
  rw [restrict sym]
  have e : slice G stamp 0 (stamp x y) = (fun u v => G u v ∧ stamp x y = stamp u v) := by
    funext u v
    simp [slice,within]
  rw [e]

end SoloWindow
