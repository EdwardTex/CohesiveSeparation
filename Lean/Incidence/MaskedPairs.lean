import NetDelta

/- Only the matching of pairs is removed. Each test forbids both
   values of any variable together, and separately forbids any
   literal satisfying its clause together with a different variable. -/
namespace MaskedPairs
open DeltaFamily NetDelta
variable {I C : Type}

inductive Point (I C : Type)
  | bit (i : I) (v : Bool)
  | test (c : C)
open Point
abbrev Face (I C : Type) := SetOf (Point I C)
def base : Face I C
  | bit .. => True
  | test _ => False
def choice (f : I → Bool) : Face I C
  | bit i v => f i = v
  | test _ => False
def pair (S : Face I C) := ∃ i, S (bit i false) ∧ S (bit i true)
variable (F : C → I → Bool → Prop)
def sat (f : I → Bool) := ∀ c, ∃ i, F c i (f i)
def post (S : Face I C) :=
  ∀ c, S (test c) → ¬pair S ∧ ∀ i v, S (bit i v) → ∀ j, j ≠ i → ∀ w, S (bit j w) → ¬F c i v
def pre (S : Face I C) := post F S ∧ ¬pair S
variable {F} {S : Face I C} {f g : I → Bool}

theorem pure (s : sub S base) : post F S :=
  fun c a => (show False from s (test c) a).elim

theorem internal (p : post F S) (e : pair S) : sub S base := by
  rintro (⟨i,v⟩|c) t
  · trivial
  exact (p c t).1 e

theorem births [Nonempty I] : change (post F) (pre F) S ↔ S = base := by
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · rintro ⟨m,n⟩
    have d : pair S := Classical.byContradiction fun no =>
      n ⟨⟨m.1,no⟩,fun T h => m.2 T h.1⟩
    have b := internal m.1 d
    exact antisym b (m.2 _ (pure (reflSub _)) b)
  rintro rfl
  exact ⟨⟨pure (reflSub _),fun T p a => internal p
    ⟨i,a (bit i false) trivial,a (bit i true) trivial⟩⟩,
    fun m => m.1.2 ⟨i,trivial,trivial⟩⟩

theorem exclusive (u : ¬pair S) (a : S (bit i v)) (b : S (bit i w)) : v = w := by
  cases v <;> cases w
  · rfl
  · exact (u ⟨i,a,b⟩).elim
  · exact (u ⟨i,b,a⟩).elim
  rfl

theorem kept : pre F (choice f) := by
  refine ⟨pure ?_,?_⟩
  · rintro (⟨i,v⟩|c) h
    · trivial
    exact h
  rintro ⟨i,(a : f i = false),(b : f i = true)⟩
  exact Bool.false_ne_true (a.symm.trans b)

theorem complete (m : maximal (pre F) S) (s : sub S base) :
    ∃ f, S = choice f := by
  classical
  let g := fun i => decide (S (bit i true))
  have a : sub S (choice g) := by
    rintro (⟨i,(_|_)⟩|c) h
    · exact decide_eq_false (fun t => m.1.2 ⟨i,h,t⟩)
    · exact decide_eq_true h
    exact s _ h
  exact ⟨g,antisym a (m.2 _ kept a)⟩

theorem assignment (other : ∀ i : I, ∃ j, j ≠ i) : maximal (pre F) (choice f) ↔ sat F f := by
  constructor
  · intro m c
    apply Classical.byContradiction
    intro no
    let T : Face I C := put (choice f) (test c)
    have l (i v) (a : T (bit i v)) : f i = v := a.resolve_right (by simp)
    have n : ¬pair T := by
      rintro ⟨i,p,q⟩
      exact Bool.false_ne_true ((l i _ p).symm.trans (l i _ q))
    have u : pre F T := by
      refine ⟨?_,n⟩
      rintro b (a|a)
      · contradiction
      have e := Point.test.inj a
      subst b
      exact ⟨n,fun i v h _ _ _ _ p => no ⟨i,(l i v h).symm ▸ p⟩⟩
    exact m.2 T u (fun _ h => .inl h) (test c) (.inr rfl)
  intro t
  refine ⟨kept,fun T h s => ?_⟩
  rintro (⟨i,v⟩|c) p
  · exact exclusive h.2 (s (bit i (f i)) rfl) p
  obtain ⟨i,u⟩ := t c
  obtain ⟨j,ne⟩ := other i
  exact (h.1 c p).2 i _ (s _ rfl) j ne _ (s _ rfl) u

theorem losses [Nonempty I] (other : ∀ i : I, ∃ j, j ≠ i) :
    change (pre F) (post F) S ↔ ∃ f, sat F f ∧ S = choice f := by
  constructor
  · rintro ⟨m,n⟩
    have b : sub S base := by
      apply Classical.byContradiction
      intro k
      exact n ⟨m.1.1,fun T t s =>
        m.2 T ⟨t,fun e => k (comp s (internal t e))⟩ s⟩
    obtain ⟨g,rfl⟩ := complete m b
    exact ⟨g,(assignment other).mp m,rfl⟩
  rintro ⟨g,t,rfl⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have m : maximal (pre F) (choice g) := (assignment other).mpr t
  refine ⟨m,fun p => ?_⟩
  have a := p.2 _ (pure (reflSub _)) (show sub (choice (C:=C) g) base from by
    rintro (⟨j,v⟩|c) h
    · trivial
    exact h)
  exact m.1.2 ⟨i,a _ trivial,a _ trivial⟩

theorem injective (h : choice (C:=C) f = choice g) : f = g := by
  funext i
  exact (show choice (C:=C) f (bit i (g i)) from h.symm ▸
    (show choice (C:=C) g (bit i (g i)) from rfl))

end MaskedPairs
