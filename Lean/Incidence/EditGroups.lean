import NetDelta

/- Distinct centres with disjoint petals. A nonempty mask names exactly
   the missing centres that a shield can tolerate. -/
namespace EditGroups
open DeltaFamily NetDelta
variable {I B C G : Type}
abbrev Mask (G : Type) := {s : G → Prop // ∃ g, s g}
inductive Point (I B C G : Type)
  | hub (g : G) | leaf (i : I) (v : B) | shield (s : Mask G) | test (c : C)
open Point
abbrev Face (I B C G : Type) := SetOf (Point I B C G)
def base : Face I B C G
  | hub .. | leaf .. => True
  | _ => False
def sheet (f : I → B) : Face I B C G
  | hub .. => True
  | leaf i v => v ≠ f i
  | _ => False
def full (S : Face I B C G) (i : I) := ∀ v, S (leaf i v)
def allBut (S : Face I B C G) (i : I) (b : B) := ∀ v, v ≠ b → S (leaf i v)
variable (p : I → G)
def event (S : Face I B C G) := ∃ i, S (hub (p i)) ∧ full S i
structure Size (W : Family (Point I B C G)) : Prop where
  mono : ∀ S T, sub S T → W S → W T
  wide : ∀ S, event p S → W S
  large : ∀ f, W (sheet f)
variable (F : C → I → B → Prop) (W : Family (Point I B C G))
def sat (f : I → B) := ∀ c, ∃ i, F c i (f i)
def post (S : Face I B C G) := W S →
  (∀ m, S (shield m) → (∀ g, m.val g → ¬S (hub g)) ∧
    ∀ i, full S i → m.val (p i)) ∧
  ∀ c, S (test c) → (∀ i, ¬full S i) ∧ ∀ i v, F c i v → ¬allBut S i v
def pre (S : Face I B C G) := post p F W S ∧ ¬event p S

variable {p F W} {S : Face I B C G} {f : I → B}
theorem pure (s : sub S base) : post p F W S :=
  fun _ => ⟨fun m h => (show False from s (shield m) h).elim,
    fun c h => (show False from s (test c) h).elim⟩

theorem internal (w : Size p W) (a : post p F W S) (e : event p S) : sub S base := by
  have q := a (w.wide _ e)
  obtain ⟨i,h,b⟩ := e
  rintro (_|_|m|c) t
  · trivial
  · trivial
  · exact (q.1 m t).1 _ ((q.1 m t).2 i b) h
  exact (q.2 c t).1 i b

theorem births [Nonempty I] (w : Size p W) :
    change (post p F W) (pre p F W) S ↔ S = base := by
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · rintro ⟨m,n⟩
    have d : event p S := Classical.byContradiction fun no =>
      n ⟨⟨m.1,no⟩,fun T h => m.2 T h.1⟩
    have b := internal w m.1 d
    exact antisym b (m.2 _ (pure (reflSub _)) b)
  rintro rfl
  exact ⟨⟨pure (reflSub _),fun T a h => internal w a
    ⟨i,h (hub (p i)) trivial,fun v => h (leaf i v) trivial⟩⟩,
    fun m => m.1.2 ⟨i,trivial,fun _ => trivial⟩⟩

theorem kept : pre p F W (sheet f) := by
  refine ⟨pure ?_,?_⟩
  · rintro (_|_|_|_) h <;> simp_all [base,sheet]
  rintro ⟨i,_,h⟩
  exact (h (f i) : f i ≠ f i) rfl

theorem centres (m : maximal (pre p F W) S) (s : sub S base) :
    ∀ g, S (hub g) := by
  classical
  intro g
  apply Classical.byContradiction
  intro no
  let b : Mask G := ⟨fun j => ¬S (hub j),g,no⟩
  let T := put S (shield b)
  have h (j) (a : T (hub j)) : S (hub j) := a.resolve_right (by simp)
  have l (i) (a : full T i) : full S i := fun v => (a v).resolve_right (by simp)
  have u : pre p F W T := by
    refine ⟨fun _ => ⟨?_,?_⟩,?_⟩
    · rintro z (a|a)
      · exact (show False from s _ a).elim
      obtain rfl := Point.shield.inj a
      exact ⟨fun j d t => d (h j t),fun i t d => m.1.2 ⟨i,d,l i t⟩⟩
    · rintro c (a|a)
      · exact (show False from s _ a).elim
      contradiction
    rintro ⟨i,a,t⟩
    exact m.1.2 ⟨i,h _ a,l _ t⟩
  exact s (shield b) (m.2 _ u (fun _ z => .inl z) _ (.inr rfl))

theorem complete (m : maximal (pre p F W) S) (s : sub S base) :
    ∃ f, S = sheet f := by
  classical
  have ex (i) : ∃ v, ¬S (leaf i v) := by
    apply Classical.byContradiction
    intro n
    exact m.1.2 ⟨i,centres m s _,fun v => Classical.byContradiction fun t => n ⟨v,t⟩⟩
  let g := fun i => Classical.choose (ex i)
  have a : sub S (sheet g) := by
    rintro (_|⟨i,v⟩|_|c) h
    · trivial
    · exact fun e => Classical.choose_spec (ex i) (show S (leaf i (g i)) from e ▸ h)
    · exact s _ h
    exact s _ h
  exact ⟨g,antisym a (m.2 _ kept a)⟩

theorem detect : allBut (sheet (G:=G) (C:=C) f) i v ↔ f i = v := by
  constructor
  · exact fun h => Classical.byContradiction fun t => (h (f i) t : f i ≠ f i) rfl
  rintro rfl
  exact fun _ h => h

theorem assignment (w : Size p W) :
    maximal (pre p F W) (sheet f) ↔ sat F f := by
  constructor
  · intro m c
    apply Classical.byContradiction
    intro no
    let T : Face I B C G := put (sheet f) (test c)
    have l (i v) (a : T (leaf i v)) : sheet (G:=G) (C:=C) f (leaf i v) :=
      a.resolve_right (by simp)
    have n (i) : ¬full T i := fun t => (l i (f i) (t _) : f i ≠ f i) rfl
    have u : pre p F W T := by
      refine ⟨fun _ => ⟨?_,?_⟩,fun ⟨i,_,t⟩ => n i t⟩
      · rintro z (a|a) <;> contradiction
      rintro b (a|a)
      · contradiction
      obtain rfl := Point.test.inj a
      refine ⟨n,fun i v h q => ?_⟩
      have k : f i = v := detect.mp (fun z y => l i z (q z y))
      exact no ⟨i,k.symm ▸ h⟩
    exact m.2 T u (fun _ h => .inl h) (test c) (.inr rfl)
  intro t
  refine ⟨kept,fun T h s => ?_⟩
  have a := h.1 (w.mono _ _ s (w.large f))
  rintro (_|⟨i,v⟩|z|c) b
  · trivial
  · intro e
    refine h.2 ⟨i,s _ trivial,fun y => ?_⟩
    by_cases k : y = f i
    · exact (e.trans k.symm) ▸ b
    exact s _ k
  · obtain ⟨j,hj⟩ := z.property
    exact (a.1 z b).1 j hj (s _ trivial)
  obtain ⟨i,u⟩ := t c
  exact (a.2 c b).2 i _ u (fun y z => s _ z)

theorem losses [Nonempty I] (w : Size p W) :
    change (pre p F W) (post p F W) S ↔ ∃ f, sat F f ∧ S = sheet f := by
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
  have b : sub (sheet (C:=C) (G:=G) g) base := by
    rintro (_|_|_|_) h <;> simp_all [sheet,base]
  obtain ⟨i⟩ := ‹Nonempty I›
  have m : maximal (pre p F W) (sheet g) := (assignment w).mpr t
  refine ⟨m,fun q => ?_⟩
  have a := q.2 _ (pure (reflSub _)) b
  exact m.1.2 ⟨i,a _ trivial,fun v => a (leaf i v) trivial⟩

theorem injective {g : I → B} (e : sheet (G:=G) (C:=C) f = sheet g) : f = g := by
  funext i
  apply (detect (C:=C) (G:=G)).mp
  rw [e]
  exact detect.mpr rfl
end EditGroups
