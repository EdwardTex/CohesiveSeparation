import LocalRules

namespace NetRegion
open DeltaFamily PrefixEnum LocalRules Layers Flat SignCover
variable {V : Type} {S : SetOf V} {G s : Rel V} {A : V → V → Prop} {x y : V}

theorem ordinary (a : Sym G) (p : IsClique G S) (n : ¬S x) :
    IsClique G (put S x) ↔ ∀ z, S z → G x z = true := by
  refine ⟨fun h z t => h x (.inr rfl) z (.inl t) (fun e => n (e.symm ▸ t)),?_⟩
  rintro h u (i|rfl) v (j|rfl) d
  · exact p u i v j d
  · exact (a _ _).trans (h _ i)
  · exact h _ j
  exact (d rfl).elim

/-- Knowing one mandatory vertex y fixes the color of x relative to S. -/
def signZone (G s : Rel V) (x y : V) : SetOf V :=
  fun z => z ≠ x ∧ G x z = true ∧ (y = z ∨ s x z = (s x y ^^ s y z))

theorem signed (a : Sym G) (b : Sym s) (p : BalancedClique G s S)
    (n : ¬S x) (u : S y) :
    BalancedClique G s (put S x) ↔ sub S (signZone G s x y) := by
  constructor
  · rintro ⟨g,f,h⟩ z t
    have nx : ∀ i, S i → x ≠ i := fun _ m e => n (e.symm ▸ m)
    refine ⟨(nx z t).symm,(ordinary a p.1 n).mp g z t,?_⟩
    by_cases e : y = z
    · exact .inl e
    have d := h y (.inl u) z (.inl t) e
    rw [h x (.inr rfl) y (.inl u) (nx y u),h x (.inr rfl) z (.inl t) (nx z t)] at d
    exact .inr (by simpa [Bool.xor_assoc] using d)
  intro h
  obtain ⟨g,f,c⟩ := p
  classical
  let tag := f y ^^ s x y
  have m : ∀ z, S z → f z = (tag ^^ s x z) := by
    intro z t
    rcases (h z t).2.2 with rfl|r
    · simp [tag]
    by_cases e : y = z
    · subst z; simp [tag]
    rw [c y u z t e,r]
    simp [tag,←Bool.xor_assoc]
  refine ⟨(ordinary a g n).mpr (fun z i => (h z i).2.1),
    fun z => if z = x then tag else f z,?_⟩
  rintro i (l|rfl) j (r|rfl) d
  · simp [(h i l).1,(h j r).1,c _ l _ r d]
  · simp [(h i l).1,m i l,b i j]
  · simp [(h j r).1,m j r]
  exact (d rfl).elim

def zone (A : V → V → Prop) (x : V) (w : Option V) : SetOf V :=
  fun z => (initial A w z ∧ A z x) ∨ (¬initial A w z ∧ A x z)

theorem directed (asym : ∀ i j, A i j → ¬A j i) (D : List V) (all : ∀ i, i ∈ D)
    (p : tournament A S) (n : ¬S x) :
    tournament A (put S x) ↔
      ∃ w, (∀ i, w = some i → S i) ∧ sub S (zone A x w) := by
  constructor
  · intro t
    have m : localNode (tournament A) S x (put S x) :=
      ⟨⟨t,reflSub _⟩,fun _ h _ => h.2⟩
    rcases ordered asym D all p m with e|⟨w,u,e⟩
    · exact (n (e ▸ (show put S x x from .inr rfl))).elim
    refine ⟨w,u,fun z r => ?_⟩
    have a : slot A S x w z := e ▸ (show put S x z from .inl r)
    exact (a.resolve_left fun g => n (g ▸ r)).2
  rintro ⟨w,u,h⟩
  have e : put S x = slot A S x w :=
    antisym (fun _ t => t.elim (fun a => .inr ⟨a,h _ a⟩) Or.inl)
      (fun _ t => t.symm.imp_left And.left)
  exact e.symm ▸ slotFeasible asym p u
end NetRegion
