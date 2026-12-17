import NetDelta

/- An omitted value encodes a digit. A second block provides a point
   to make each literal test as large as the guard of a whole block. -/
namespace MaskDigits
open DeltaFamily NetDelta
variable {I C B : Type}

inductive Point (I B C : Type)
  | val (i : I) (v : B)
  | test (c : C)
open Point
abbrev Face (I B C : Type) := SetOf (Point I B C)
def base : Face I B C
  | val .. => True
  | test _ => False
def choice (f : I → B) : Face I B C
  | val i v => v ≠ f i
  | test _ => False
def full (S : Face I B C) := ∃ i, ∀ v, S (val i v)
def exceptAt (S : Face I B C) (i : I) (b : B) := ∀ v, v ≠ b → S (val i v)
variable (F : C → I → B → Prop)
def sat (f : I → B) := ∀ c, ∃ i, F c i (f i)
def post (S : Face I B C) :=
  ∀ c, S (test c) → ¬full S ∧ ∀ i v, exceptAt S i v → ∀ j, j ≠ i →
    ∀ w, S (val j w) → ¬F c i v
def pre (S : Face I B C) := post F S ∧ ¬full S
variable {F} {S : Face I B C} {f g : I → B}

theorem pure (s : sub S base) : post F S :=
  fun c a => (show False from s (test c) a).elim

theorem internal (p : post F S) (e : full S) : sub S base := by
  rintro (⟨i,v⟩|c) t
  · trivial
  exact (p c t).1 e

theorem births [Nonempty I] : change (post F) (pre F) S ↔ S = base := by
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · rintro ⟨m,n⟩
    have d : full S := Classical.byContradiction fun no =>
      n ⟨⟨m.1,no⟩,fun T h => m.2 T h.1⟩
    have b := internal m.1 d
    exact antisym b (m.2 _ (pure (reflSub _)) b)
  rintro rfl
  exact ⟨⟨pure (reflSub _),fun T p a => internal p
    ⟨i,fun v => a (val i v) trivial⟩⟩,fun m => m.1.2 ⟨i,fun _ => trivial⟩⟩

theorem kept : pre F (choice f) := by
  refine ⟨pure ?_,?_⟩
  · rintro (⟨i,v⟩|c) h
    · trivial
    exact h
  rintro ⟨i,p⟩
  exact (p (f i) : f i ≠ f i) rfl

theorem complete (m : maximal (pre F) S) (s : sub S base) :
    ∃ f, S = choice f := by
  have ex (i) : ∃ v, ¬S (val i v) :=
    Classical.byContradiction fun n => m.1.2 ⟨i,fun v =>
      Classical.byContradiction fun a => n ⟨v,a⟩⟩
  let g := fun i => Classical.choose (ex i)
  have a : sub S (choice g) := by
    rintro (⟨i,v⟩|c) h
    · exact fun e => Classical.choose_spec (ex i) (show S (val i (g i)) from e ▸ h)
    exact s _ h
  exact ⟨g,antisym a (m.2 _ kept a)⟩

theorem detect : exceptAt (choice (C:=C) f) i v ↔ f i = v := by
  constructor
  · exact fun p => Classical.byContradiction fun h => (p (f i) h : f i ≠ f i) rfl
  rintro rfl
  exact fun _ n => n

variable (other : ∀ i : I, ∃ j, j ≠ i) (two : ∀ v : B, ∃ w, w ≠ v)
include other two in
theorem assignment : maximal (pre F) (choice f) ↔ sat F f := by
  constructor
  · intro m c
    apply Classical.byContradiction
    intro no
    let T : Face I B C := put (choice f) (test c)
    have l (i v) (a : T (val i v)) : v ≠ f i := a.resolve_right (by simp)
    have n : ¬full T := by
      rintro ⟨i,p⟩
      exact l i _ (p _) rfl
    have u : pre F T := by
      refine ⟨?_,n⟩
      rintro b (a|a)
      · contradiction
      have e := Point.test.inj a
      subst b
      refine ⟨n,fun i v h _ _ _ _ p => ?_⟩
      have eq : f i = v := (detect (C:=C)).mp (fun w j => l i w (h w j))
      exact no ⟨i,eq.symm ▸ p⟩
    exact m.2 T u (fun _ h => .inl h) (test c) (.inr rfl)
  intro t
  refine ⟨kept,fun T h s => ?_⟩
  rintro (⟨i,v⟩|c) p
  · intro e
    refine h.2 ⟨i,fun w => ?_⟩
    by_cases u : w = f i
    · exact (e.trans u.symm) ▸ p
    exact s _ u
  obtain ⟨i,u⟩ := t c
  obtain ⟨j,ne⟩ := other i
  obtain ⟨w,l⟩ := two (f j)
  exact (h.1 c p).2 i _ (fun _ y => s _ y) j ne w (s _ l) u

include other two in
theorem losses [Nonempty I] :
    change (pre F) (post F) S ↔ ∃ f, sat F f ∧ S = choice f := by
  constructor
  · rintro ⟨m,n⟩
    have b : sub S base := by
      apply Classical.byContradiction
      intro k
      exact n ⟨m.1.1,fun T t s =>
        m.2 T ⟨t,fun e => k (comp s (internal t e))⟩ s⟩
    obtain ⟨g,rfl⟩ := complete m b
    exact ⟨g,(assignment other two).mp m,rfl⟩
  rintro ⟨g,t,rfl⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have m : maximal (pre F) (choice g) := (assignment other two).mpr t
  refine ⟨m,fun p => ?_⟩
  have a := p.2 _ (pure (reflSub _)) (show sub (choice (C:=C) g) base from by
    rintro (⟨j,v⟩|c) h
    · trivial
    exact h)
  exact m.1.2 ⟨i,fun _ => a _ trivial⟩

theorem injective (h : choice (C:=C) f = choice g) : f = g := by
  funext i
  apply (detect (C:=C)).mp
  rw [h]
  exact detect.mpr rfl

end MaskDigits
