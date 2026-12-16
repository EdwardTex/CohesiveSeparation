import TwinCache

/- A link has a vertex for each possible next point and an edge if two
   points can be added together. The higher faces need not be flag. -/
namespace LinkCopy
variable {V : Type}

structure Shadow (V : Type) where
  mem : V → Prop
  edge : V → V → Prop
  valid : ∀ i j, edge i j → mem i
  sym : ∀ i j, edge i j → edge j i
  strict : ∀ i, ¬edge i i

structure Pull (G H : Shadow V) (f : V → V) : Prop where
  mem : ∀ i, H.mem i ↔ G.mem (f i)
  edge : ∀ i j, H.edge i j ↔ G.edge (f i) (f j)

structure Edit (G H : Shadow V) (f : V → V) (x r : V)  : Prop extends Pull G H f where
  shift : f x = r
  rest : ∀ i, i ≠ x → f i = i
  diff : r ≠ x
  keepMem : ∀ i, G.mem i → H.mem i
  keep : ∀ i j, G.edge i j → H.edge i j

variable {F G H : Shadow V} {ρ f : V → V} {x r a b : V}

def dominates (G : Shadow V) (b a : V) :=
  b ≠ a ∧ ∀ i, G.edge a i → G.edge b i

def moved (G : Shadow V) (ρ : V → V) :=
  ∀ a, G.mem a → ρ a ≠ a → ∃ b, dominates G b a

theorem compose (p : Pull F G ρ) (e : Edit G H f x r) : Pull F H (ρ ∘ f) :=
  ⟨fun i => (e.mem i).trans (p.mem _),fun i j => (e.edge i j).trans (p.edge _ _)⟩

theorem copied (e : Edit G H f x r) : dominates H r x := by
  refine ⟨e.diff,fun i h => (e.edge _ _).mpr ?_⟩
  rw [e.rest _ e.diff,← e.shift]
  exact (e.edge _ _).mp h

theorem incompatible (d : dominates G b a) : ¬G.edge a b :=
  fun h => G.strict _ (d.2 b h)

theorem persist (e : Edit G H f x r) (d : dominates G b a) (u : a ≠ x) :
    dominates H b a := by
  refine ⟨d.1,fun i h => ?_⟩
  have z := (e.edge _ _).mp h
  rw [e.rest a u] at z
  by_cases w : b=x
  · subst b
    by_cases g : i=x
    · subst i
      rw [e.shift] at z
      have l := e.keep _ _ (d.2 r z)
      exact (incompatible (copied e) l).elim
    rw [e.rest i g] at z
    exact e.keep _ _ (d.2 _ z)
  apply (e.edge _ _).mpr
  rw [e.rest _ w]
  exact d.2 _ z

theorem advance (e : Edit G H f x r) (m : moved G ρ) :
    moved H (ρ ∘ f) := by
  intro a h n
  by_cases u : a=x
  · subst a
    exact ⟨r,copied e⟩
  have p := (e.mem a).mp h
  simp only [Function.comp_apply,e.rest a u] at n p
  obtain ⟨b,d⟩ := m a p n
  exact ⟨b,persist e d u⟩

end LinkCopy
