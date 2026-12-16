import RootPeel

/- Concrete certificates for the realization of recursive type rules. -/
namespace RootWire
open RootPeel DeltaFamily Cone
variable {A B V : Type} {n : Nat}

-- Along a wire, the bags meeting each vertex form an interval.
-- A set meeting pairwise in bags therefore lies in a single bag.
theorem bag (S : V → Prop) (lo hi : V → Nat)
    (top : ∃ x, S x ∧ ∀ y, S y → lo y ≤ lo x)
    (pair : ∀ x y, S x → S y → ∃ t, lo x ≤ t ∧ t ≤ hi y) :
    ∃ t, ∀ y, S y → lo y ≤ t ∧ t ≤ hi y := by
  obtain ⟨x,h,m⟩ := top
  refine ⟨lo x,fun y q => ⟨m y q,?_⟩⟩
  obtain ⟨t,a,b⟩ := pair x y h q
  exact Nat.le_trans a b

-- One coordinate per face. A fresh vertex in a nonboundary face
-- can set its coordinate independently of all the other faces.
theorem fill {I J T : Type} (incident : I → J → Prop) (old : I → Prop)
    (boundary : J) (fresh : ∀ j, j ≠ boundary → ∃ i, ¬old i ∧ incident i j)
    (base : I → J → T) (readout : J → (I → T) → T) (want : J → T)
    (fixed : readout boundary (fun i => base i boundary) = want boundary)
    (solve : ∀ j i, incident i j → ∃ f : I → T, readout j f = want j ∧
      ∀ k, k ≠ i → f k = base k j) :
    ∃ out : I → J → T, (∀ i, old i → out i = base i) ∧
      ∀ j, readout j (fun i => out i j) = want j := by
  have h : ∀ j, ∃ f : I → T, readout j f = want j ∧ ∀ k, old k → f k = base k j := by
    intro j
    by_cases e : j = boundary
    · subst j
      exact ⟨_,fixed,fun _ _ => rfl⟩
    obtain ⟨i,n,r⟩ := fresh j e
    obtain ⟨f,p,q⟩ := solve j i r
    exact ⟨f,p,fun k u => q k (fun b => n (b ▸ u))⟩
  exact ⟨fun i j => Classical.choose (h j) i,fun i q =>
    funext (fun j => (Classical.choose_spec (h j)).2 i q),
    fun j => (Classical.choose_spec (h j)).1⟩

-- A receiver has n permanent keys and one further key iff a child is live.
theorem deficit {P Q : A → Prop} (low : Many n P)
    (cap : ¬Many (n+1) P) (newKey : ∀ x, Q x → ¬P x) :
    Many (n+1) (fun a => P a ∨ Q a) ↔ ∃ a, Q a := by
  constructor
  · intro h
    exact Classical.byContradiction fun u =>
      cap (BlockTools.mono (fun x p => p.resolve_right (fun y => u ⟨x,y⟩)) h)
  rintro ⟨x,q⟩
  apply BlockTools.mono _ (BlockTools.addOne x low (newKey x q))
  rintro _ (rfl|p)
  · exact Or.inr q
  exact Or.inl p

theorem split {P : A → Prop} (x y : A) (ne : x ≠ y) (u v : Prop)
    (low : Many n P) (cap : ¬Many (n+1) P) (a : ¬P x) (b : ¬P y) :
    Many (n+2) (fun z => P z ∨ (z = x ∧ u) ∨ (z = y ∧ v)) ↔ u ∧ v := by
  have bound : ∀ z, ¬Many (n+2) (fun w => P w ∨ w = z) := by
    intro z h
    obtain ⟨f,p,d⟩ := h
    by_cases t : ∃ i, f i = z
    · obtain ⟨i,rfl⟩ := t
      have aux : ∃ g : Fin (n+1) → Fin (n+2), (∀ j, g j ≠ i) ∧ ∀ j k, g j = g k → j = k := by
        refine ⟨fun j => if j.val < i.val then (⟨j.val,by omega⟩ : Fin (n+2)) else ⟨j.val+1,by omega⟩,?_,?_⟩
        · intro j; dsimp only; split <;> intro eq <;> have q := congrArg Fin.val eq <;> dsimp at q <;> omega
        intro j k; dsimp only; split <;> split <;> intro eq <;> have q := congrArg Fin.val eq <;> dsimp at q <;> omega
      obtain ⟨g,r,s⟩ := aux
      exact cap ⟨fun j => f (g j),fun j => (p _).resolve_right (fun e => r j (d _ _ e)),
        fun j k e => s _ _ (d _ _ e)⟩
    exact cap (BlockTools.weaken (k:=n+1) (K:=n+2) (by omega) ⟨f,fun i => (p i).resolve_right (fun e => t ⟨i,e⟩),d⟩)
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro k
      exact bound y (BlockTools.mono (fun _ z => z.imp_right
        (fun t => (t.resolve_left (fun m => k m.2)).1)) h)
    apply Classical.byContradiction
    intro k
    exact bound x (BlockTools.mono (fun _ z => z.imp_right
      (fun t => (t.resolve_right (fun m => k m.2)).1)) h)
  rintro ⟨i,j⟩
  apply BlockTools.mono _ (BlockTools.addOne y (BlockTools.addOne x low a)
    (fun h => h.elim (fun k => ne k.symm) b))
  rintro z (rfl|rfl|k)
  · exact .inr (.inr ⟨rfl,j⟩)
  · exact .inr (.inl ⟨rfl,i⟩)
  exact .inl k

-- At an isolated edit the t other copies supply at most t keys.
theorem copies {k t : Nat} (le : t < k) (input active : Prop) [Decidable input] [Decidable active] :
    k ≤ k - (t+1) + (if input then t + (if active then 1 else 0) else 0)
      ↔ input ∧ active := by
  by_cases p : input <;> by_cases q : active <;> simp [p,q] <;> omega

end RootWire
