import ForkCover
import SparseMask

namespace ForkSeed
open DeltaFamily RidgeRead
variable {V : Type} {P : Family V} {E A B : SetOf V}

def envelope (P : Family V) (A : SetOf V) := fun x => P (put A x)

theorem inside (h : hereditary P) {C : SetOf V} (m : P C) (a : sub A C) :
    sub C (envelope P A) :=
  fun _ g => h _ _ (fun y t => t.elim (a y) (fun e => e.symm ▸ g)) m

theorem finish (h : hereditary P) (m : P A) (test : P (envelope P A)) :
    maximal P (envelope P A) ∧ sub A (envelope P A) := by
  have a := inside h m (reflSub A)
  exact ⟨⟨test,fun _ q s => inside h q (comp a s)⟩,a⟩

-- A minimal failed extension loses at least one containing facet
-- at every branch and the remaining seed still has a completion.
theorem descend (h : hereditary P) (c : complete P)
    {T : SetOf V} {v : V} (m : T v) (a : sub T (envelope P A))
    (bad : ¬P (union A T)) (small : P (union A (drop T v))) :
    P (put A v) ∧ ∃ C, maximal P C ∧ sub A C ∧ ¬C v := by
  obtain ⟨C,b,s⟩ := c _ small
  refine ⟨a v m,C,b,fun x t => s x (.inl t),?_⟩
  intro g
  apply bad
  apply h _ _ _ b.1
  rintro x (d|d)
  · exact s x (.inl d)
  by_cases e : x = v
  · exact e.symm ▸ g
  exact s x (.inr ⟨d,e⟩)

-- The obstruction supplied by the bounded table already contains
-- a pair separating the two completions. Neither point lies in E.
theorem pair (h : hereditary P) (c : complete P)
    (only : ∀ U T Z, birth P E U → birth P E T → birth P E Z →
      U = T ∨ U = Z ∨ T = Z)
    (feas : P E) (incl : sub B (envelope P E)) (bad : ¬ P B) :
    ∃ a b, B a ∧ B b ∧ ¬ E a ∧ ¬ E b ∧ ¬ P (put (put E a) b) := by
  have miss : ∀ F, P F → ∃ v, B v ∧ ¬ F v := by
    intro F m
    apply Classical.byContradiction
    intro n
    exact bad (h _ _ (fun v t => Classical.byContradiction fun q => n ⟨v,t,q⟩) m)
  obtain ⟨U,u,g⟩ := c _ feas
  obtain ⟨a,s,x⟩ := miss U u.1
  obtain ⟨T,t,k⟩ := c _ (incl a s)
  obtain ⟨b,d,y⟩ := miss T t.1
  refine ⟨a,b,s,d,fun z => x (g a z),fun z => y (k b (.inl z)),?_⟩
  intro ok
  obtain ⟨Z,z,l⟩ := c _ ok
  have ne : U ≠ T := fun e => x (e.symm ▸ k a (.inr rfl))
  have no : U ≠ Z := fun e => x (e.symm ▸ l a (.inl (.inr rfl)))
  have eq := only U T Z (birthIff.mpr ⟨u,g⟩)
    (birthIff.mpr ⟨t,fun _ q => k _ (.inl q)⟩)
    (birthIff.mpr ⟨z,fun _ q => l _ (.inl (.inl q))⟩)
  exact y (((eq.resolve_left ne).resolve_left no).symm ▸ l b (.inr rfl))


-- When there are at most two facets, any incompatible pair
-- names the two different facets, including their intersection.
theorem two (h : hereditary P) (c : complete P)
    (only : ∀ U T Z, birth P E U → birth P E T → birth P E Z →
      U = T ∨ U = Z ∨ T = Z) {a b : V}
    (x : P (put E a)) (y : P (put E b)) (bad : ¬P (put (put E a) b)) :
    ∀ F, birth P E F ↔ F = envelope P (put E a) ∨ F = envelope P (put E b) := by
  obtain ⟨U,u,m⟩ := c _ x
  obtain ⟨T,t,n⟩ := c _ y
  have g : birth P E U := birthIff.mpr ⟨u,fun _ q => m _ (.inl q)⟩
  have k : birth P E T := birthIff.mpr ⟨t,fun _ q => n _ (.inl q)⟩
  have miss : ¬U b := fun z =>
    bad (h _ _ (fun w d => d.elim (m w) (fun e => e.symm ▸ z)) u.1)
  have left : ¬T a := fun z => bad (h _ T (by
    rintro w ((q|rfl)|rfl)
    · exact n w (.inl q)
    · exact z
    · exact n _ (.inr rfl)) t.1)
  have ne : U ≠ T := fun e => miss (e.symm ▸ n b (.inr rfl))
  have pick : ∀ F, birth P E F → F = U ∨ F = T := fun F r =>
    ((only U T F g k r).resolve_left ne).imp Eq.symm Eq.symm
  have first : U = envelope P (put E a) := by
    apply single h c (birthIff.mpr ⟨u,m⟩)
    intro F f
    obtain ⟨d,l⟩ := birthIff.mp f
    exact (pick F (birthIff.mpr ⟨d,fun _ q => l _ (.inl q)⟩)).resolve_right
      (fun e => left (e ▸ l a (.inr rfl)))
  have second : T = envelope P (put E b) := by
    apply single h c (birthIff.mpr ⟨t,n⟩)
    intro F f
    obtain ⟨d,l⟩ := birthIff.mp f
    exact (pick F (birthIff.mpr ⟨d,fun _ q => l _ (.inl q)⟩)).resolve_left
      (fun e => miss (e ▸ l b (.inr rfl)))
  rw [←first,←second]
  exact fun F => ⟨pick F,fun z => z.elim (fun e => e.symm ▸ g) (fun e => e.symm ▸ k)⟩

end ForkSeed
