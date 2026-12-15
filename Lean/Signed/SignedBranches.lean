import SignedQuant

/- Abstract ordered family shared by two constructions. A complete outer
   assignment can be retained alone, or extended by one witness of type Y.
   The second kind of extension has its own (possibly multiple) witnesses. -/
namespace SignedBranches
open DeltaFamily
variable {I Y Z : Type}
abbrev Atom (I Y Z : Type) := Sum (I × Bool) (Sum Y Z)
def flat (f : I → Bool) : SetOf (Atom I Y Z)
  | .inl (i,b) => b = f i
  | .inr _ => False
def branch (f : I → Bool) (w : Sum Y Z) := put (flat f) (.inr w)
variable (F : (I → Bool) → Y → Prop) (G : (I → Bool) → Z → Prop)
def allowed (on : Prop) (f : I → Bool) : Sum Y Z → Prop
  | .inl y => F f y
  | .inr z => on ∧ G f z
def family (on : Prop) : Family (Atom I Y Z) :=
  fun A => ∃ f, sub A (flat f) ∨ ∃ w, allowed F G on f w ∧ sub A (branch f w)

variable {F G} {A : SetOf (Atom I Y Z)} {on : Prop} {f g : I → Bool} {w v : Sum Y Z}

theorem eqBits (h : sub (flat f : SetOf (Atom I Y Z)) (branch g w)) : f = g := by
  funext i
  rcases h (.inl (i,f i)) rfl with q|q
  · exact q
  · cases q

theorem eqWitness (h : sub (branch f w) (branch g v)) : f = g ∧ w = v := by
  refine ⟨eqBits (fun _ t => h _ (.inl t)),?_⟩
  rcases h (.inr w) (.inr rfl) with q|q
  · exact False.elim q
  · exact Sum.inr.inj q

theorem top (h : allowed F G on f w) : maximal (family F G on) (branch f w) := by
  refine ⟨⟨f,.inr ⟨w,h,reflSub _⟩⟩,?_⟩
  rintro B ⟨g,t|⟨v,_,t⟩⟩ s
  · exact False.elim (t _ (s _ (.inr rfl)))
  · obtain ⟨rfl,rfl⟩ := eqWitness (comp s t)
    exact t

theorem low :
    maximal (family F G on) (flat f) ↔ ∀ w, ¬allowed F G on f w := by
  constructor
  · intro m v a
    exact m.2 _ (top a).1 (fun _ t => .inl t) (.inr v) (.inr rfl)
  · intro n
    refine ⟨⟨f,.inl (reflSub _)⟩,?_⟩
    rintro B ⟨g,t|⟨v,a,t⟩⟩ s
    · have e : f = g := by
        funext i
        exact t _ (s (.inl (i,f i)) rfl)
      exact e.symm ▸ t
    · have e := eqBits (comp s t)
      exact (n v (e.symm ▸ a)).elim

theorem loss :
    (maximal (family F G False) A ∧ ¬maximal (family F G True) A) ↔
      ∃ f, (∀ y, ¬F f y) ∧ (∃ z, G f z) ∧ A = flat f := by
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨f,t|⟨w,a,t⟩⟩ := m.1
    · have e := antisym t (m.2 _ ⟨f,.inl (reflSub _)⟩ t)
      subst A
      have h : ∀ y, ¬F f y := fun y => low.mp m (.inl y)
      refine ⟨f,h,?_,rfl⟩
      apply Classical.byContradiction
      intro b
      refine n (low.mpr ?_)
      rintro (y|z) d
      · exact h y d
      · exact b ⟨z,d.2⟩
    · have e := antisym t (m.2 _ (top a).1 t)
      subst A
      cases w with
      | inl y => exact (n (top a)).elim -- the old branch is permanent
      | inr z => exact a.1.elim
  · rintro ⟨f,h,⟨z,q⟩,rfl⟩
    refine ⟨low.mpr ?_,fun m => low.mp m (.inr z) ⟨trivial,q⟩⟩
    rintro (y|u) a
    · exact h y a
    · exact a.1

/- In the Core repair construction, the free block must be present in
   any new maximum. Before repair it requires both copies of a witness.
   Each copy is optional, and copies have no conflicts with one another. -/
structure State (Y : Type) where
  blockOn : Prop
  left : Option Y
  right : Option Y

def below (a b : State Y) :=
  (a.blockOn → b.blockOn) ∧ (∀ y, a.left = some y → b.left = some y) ∧
  ∀ y, a.right = some y → b.right = some y
def legal (R : Y → Prop) (on : Prop) (a : State Y) :=
  (∀ y, a.left = some y → R y) ∧ (∀ y, a.right = some y → R y) ∧
  (a.blockOn → on ∨ (a.left ≠ none ∧ a.right ≠ none))
def maxState (R : Y → Prop) (on : Prop) (a : State Y) :=
  legal R on a ∧ ∀ b, legal R on b → below a b → below b a

variable {R : Y → Prop} {a : State Y}

theorem repair :
    (maxState R True a ∧ ¬maxState R False a) ↔
      (∀ y, ¬R y) ∧ a.blockOn ∧ a.left = none ∧ a.right = none := by
  constructor
  · rintro ⟨⟨⟨l,r,_⟩,mx⟩,old⟩
    have active := (mx ⟨True,a.left,a.right⟩ ⟨l,r,fun _ => .inl trivial⟩
      ⟨fun _ => trivial,fun _ t => t,fun _ t => t⟩).1 trivial
    have no : ∀ y, ¬R y := by
      intro y d
      have lhs : a.left ≠ none := by
        intro e
        have u := (mx ⟨True,some y,a.right⟩
          ⟨by simp [d],r,fun _ => .inl trivial⟩
          ⟨fun _ => trivial,by simp [e],fun _ t => t⟩).2.1 y rfl
        simp [e] at u
      have rhs : a.right ≠ none := by
        intro e
        have u := (mx ⟨True,a.left,some y⟩
          ⟨l,by simp [d],fun _ => .inl trivial⟩
          ⟨fun _ => trivial,fun _ t => t,by simp [e]⟩).2.2 y rfl
        simp [e] at u
      exact old ⟨⟨l,r,fun _ => .inr ⟨lhs,rhs⟩⟩,fun b t =>
        mx b ⟨t.1,t.2.1,fun _ => .inl trivial⟩⟩
    refine ⟨no,active,?_,?_⟩
    · cases e : a.left with
      | none => rfl
      | some y => exact (no y (l y e)).elim
    · cases e : a.right with
      | none => rfl
      | some y => exact (no y (r y e)).elim
  · rintro ⟨no,hit,l,r⟩
    refine ⟨⟨⟨by simp [l],by simp [r],fun _ => .inl trivial⟩,?_⟩,?_⟩
    · exact fun _ h _ => ⟨fun _ => hit,fun y m => (no y (h.1 y m)).elim,
        fun y m => (no y (h.2.1 y m)).elim⟩
    · intro t
      exact (t.1.2.2 hit).elim id (fun h => h.1 l)
end SignedBranches
