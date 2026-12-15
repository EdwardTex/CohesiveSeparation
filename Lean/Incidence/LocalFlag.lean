import PartRigid

namespace LocalFlag
open DeltaFamily PartRigid
variable {V T : Type} {E : SetOf V} {x y : V}
  {G : V → V → Prop} {s : V → V → Bool} {time : V → V → T}

def balanced (G : V → V → Prop) (s : V → V → Bool) (X : SetOf V) :=
  ∃ f : V → Bool, ∀ u v, X u → X v → u ≠ v → G u v ∧ s u v = (f u ^^ f v)

noncomputable def phase (s : V → V → Bool) (x u : V) : Bool :=
  open scoped Classical in if u = x then false else s x u

theorem normalize {W : SetOf V} (b : balanced G s W) (a : W x) :
    ∀ u v, W u → W v → u ≠ v → G u v ∧ s u v = (phase s x u ^^ phase s x v) := by
  obtain ⟨f,h⟩ := b
  have eq (u) (p : W u) : phase s x u = (f x ^^ f u) := by
    by_cases q : u = x
    · subst u
      simp [phase]
    simp [phase,q,(h x u a p (Ne.symm q)).2]
  intro u v p q n
  rw [eq u p,eq v q,(h _ _ p q n).2]
  refine ⟨(h _ _ p q n).1,?_⟩
  cases f x <;> cases f u <;> cases f v <;> rfl

theorem signed (a : E x) : localFlag (balanced G s) E := by
  intro X h
  refine ⟨phase s x,?_⟩
  intro u v p q n
  obtain ⟨W,b,m,c,d⟩ := h u v p q
  exact normalize b (m _ a) u v c d n

def simultaneous (G : V → V → Prop) (time : V → V → T) (X : SetOf V) :=
  ∃ t, ∀ u v, X u → X v → u ≠ v → G u v ∧ time u v = t

theorem temporal (a : E x) (b : E y) (d : x ≠ y) :
    localFlag (simultaneous G time) E := by
  intro X h
  refine ⟨time x y,?_⟩
  intro u v p q n
  obtain ⟨W,⟨t,g⟩,m,i,j⟩ := h u v p q
  rw [(g x y (m _ a) (m _ b) d).2]
  exact g _ _ i j n

end LocalFlag
