import NetDelta

/- One common point. An assignment omits exactly one value from each
   petal. A test recognizes an omission by the presence of all other
   values on that petal. -/
namespace StarBatch
open DeltaFamily NetDelta
variable {I B C : Type}
inductive Point (I B C : Type)
  | hub | leaf (i : I) (v : B) | shield | test (c : C)
open Point
abbrev Face (I B C : Type) := SetOf (Point I B C)
def base : Face I B C
  | hub | leaf .. => True
  | _ => False
def sheet (f : I → B) : Face I B C
  | hub => True
  | leaf i v => v ≠ f i
  | _ => False
def full (S : Face I B C) := ∃ i, ∀ v, S (leaf i v)
def allBut (S : Face I B C) (i : I) (b : B) := ∀ v, v ≠ b → S (leaf i v)
def event (S : Face I B C) := S hub ∧ full S
structure Size (W : Family (Point I B C)) : Prop where
  mono : ∀ S T, sub S T → W S → W T
  wide : ∀ S, event S → W S
  large : ∀ f, W (sheet f)
variable (F : C → I → B → Prop) (W : Family (Point I B C))
def sat (f : I → B) := ∀ c, ∃ i, F c i (f i)
def post (S : Face I B C) := W S →
  (S shield → ¬S hub) ∧
  ∀ c, S (test c) → ¬full S ∧ ∀ i v, F c i v → ¬allBut S i v
def pre (S : Face I B C) := post F W S ∧ ¬event S

variable {F W} {S : Face I B C} {f : I → B}
theorem pure (s : sub S base) : post F W S :=
  fun _ => ⟨fun m => (show False from s shield m).elim,
    fun c m => (show False from s (test c) m).elim⟩

theorem internal (w : Size W) (p : post F W S) (e : event S) : sub S base := by
  rintro (_|_|_|c) t
  · trivial
  · trivial
  · exact (p (w.wide _ e)).1 t e.1
  exact ((p (w.wide _ e)).2 c t).1 e.2

theorem births [Nonempty I] (w : Size W) :
    change (post F W) (pre F W) S ↔ S = base := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have e : event (base (I:=I) (B:=B) (C:=C)) := ⟨trivial,i,fun _ => trivial⟩
  constructor
  · rintro ⟨m,n⟩
    have d : event S := Classical.byContradiction fun no =>
      n ⟨⟨m.1,no⟩,fun T h => m.2 T h.1⟩
    have b := internal w m.1 d
    exact antisym b (m.2 _ (pure (reflSub _)) b)
  rintro rfl
  exact ⟨⟨pure (reflSub _),fun T p a => internal w p
    ⟨a hub e.1,i,fun v => a (leaf i v) trivial⟩⟩,fun m => m.1.2 e⟩

theorem kept : pre F W (sheet f) := by
  refine ⟨pure ?_,?_⟩
  · rintro (_|_|_|_) h <;> simp_all [base,sheet]
  rintro ⟨_,i,h⟩
  exact (h (f i) : f i ≠ f i) rfl

theorem complete (m : maximal (pre F W) S) (s : sub S base) :
    ∃ f, S = sheet f := by
  classical
  have d : S hub := by
    apply Classical.byContradiction
    intro n
    have a : ¬put S shield hub := fun h => n (h.resolve_right (by simp))
    have t : pre F W (put S shield) := by
      refine ⟨fun _ => ⟨fun _ => a,?_⟩,fun h => a h.1⟩
      rintro c (h|h)
      · exact (show False from s _ h).elim
      contradiction
    exact s shield (m.2 _ t (fun _ z => .inl z) _ (.inr rfl))
  have ex (i) : ∃ v, ¬S (leaf i v) := by
    apply Classical.byContradiction
    intro n
    exact m.1.2 ⟨d,i,fun v => Classical.byContradiction fun t => n ⟨v,t⟩⟩
  let g := fun i => Classical.choose (ex i)
  have a : sub S (sheet g) := by
    rintro (_|⟨i,v⟩|_|c) h
    · trivial
    · exact fun e => Classical.choose_spec (ex i) (show S (leaf i (g i)) from e ▸ h)
    · exact s _ h
    exact s _ h
  exact ⟨g,antisym a (m.2 _ kept a)⟩

theorem detect : allBut (sheet (C:=C) f) i v ↔ f i = v := by
  constructor
  · exact fun p => Classical.byContradiction fun h => (p (f i) h : f i ≠ f i) rfl
  rintro rfl
  exact fun _ n => n

theorem assignment (w : Size W) :
    maximal (pre F W) (sheet f) ↔ sat F f := by
  constructor
  · intro m c
    apply Classical.byContradiction
    intro no
    let T : Face I B C := put (sheet f) (test c)
    have l (i v) (a : T (leaf i v)) : sheet (C:=C) f (leaf i v) :=
      a.resolve_right (by simp)
    have n : ¬full T := by
      rintro ⟨i,p⟩
      exact (l i (f i) (p _) : f i ≠ f i) rfl
    have u : pre F W T := by
      refine ⟨fun _ => ⟨?_,?_⟩,fun h => n h.2⟩
      · rintro (a|a) <;> contradiction
      rintro b (a|a)
      · contradiction
      have e := Point.test.inj a
      subst b
      refine ⟨n,fun i v p q => ?_⟩
      have k : f i = v := detect.mp (fun z y => l i z (q z y))
      exact no ⟨i,k.symm ▸ p⟩
    exact m.2 T u (fun _ h => .inl h) (test c) (.inr rfl)
  intro t
  refine ⟨kept,fun T h s => ?_⟩
  have a := h.1 (w.mono _ _ s (w.large f))
  have b := s hub trivial
  rintro (_|⟨i,v⟩|_|c) p
  · trivial
  · intro e
    refine h.2 ⟨b,i,fun z => ?_⟩
    by_cases k : z = f i
    · exact (e.trans k.symm) ▸ p
    exact s _ k
  · exact a.1 p b
  obtain ⟨i,u⟩ := t c
  exact (a.2 c p).2 i _ u (fun z y => s _ y)

theorem losses [Nonempty I] (w : Size W) :
    change (pre F W) (post F W) S ↔ ∃ f, sat F f ∧ S = sheet f := by
  constructor
  · rintro ⟨m,n⟩
    have b : sub S base := by
      apply Classical.byContradiction
      intro k
      exact n ⟨m.1.1,fun T t s =>
        m.2 T ⟨t,fun e => k (comp s (internal w t e))⟩ s⟩
    obtain ⟨g,rfl⟩ := complete m b
    exact ⟨g,(assignment w).mp m,rfl⟩
  rintro ⟨g,t,rfl⟩
  have b : sub (sheet (C:=C) g) base := by
    rintro (_|_|_|_) h <;> simp_all [sheet,base]
  obtain ⟨i⟩ := ‹Nonempty I›
  have m : maximal (pre F W) (sheet g) := (assignment w).mpr t
  refine ⟨m,fun p => ?_⟩
  have a := p.2 _ (pure (reflSub _)) b
  exact m.1.2 ⟨a hub trivial,i,fun v => a (leaf i v) trivial⟩

theorem injective {g : I → B} (e : sheet (C:=C) f = sheet g) : f = g := by
  funext i
  apply (detect (C:=C)).mp
  rw [e]
  exact detect.mpr rfl
end StarBatch
