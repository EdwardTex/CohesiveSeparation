import SignedSeal

/- One free binary choice per outer bit. At most one proof branch,
   either an inner satisfying assignment or the newly enabled key. -/
namespace SignedQuant
open DeltaFamily
variable {I Y : Type}
abbrev Atom (I Y : Type) := Sum (I × Bool) (Option Y)
def base (Y : Type) (f : I → Bool) : SetOf (Atom I Y)
  | .inl (i,b) => b = f i
  | .inr _ => False
def plus (f : I → Bool) (w : Option Y) := put (base Y f) (.inr w)
def key (I Y : Type) : SetOf (Atom I Y) := fun t => t = .inr none
def free (A : SetOf (Atom I Y)) (f : I → Bool) :=
  ∀ i b, A (.inl (i,b)) → b = f i
def mode (R : (I → Bool) → Y → Prop) (A : SetOf (Atom I Y)) :=
  ∃ f, free A f ∧ ((∀ w, ¬A (.inr w)) ∨
    ∃ w, A (.inr w) ∧ (∀ v, A (.inr v) → v = w) ∧ (∀ y, w = some y → R f y))
variable {R : (I → Bool) → Y → Prop} {A : SetOf (Atom I Y)} {f g : I → Bool}

theorem fixes (s : sub (base Y f) A) (q : free A g) : f = g := by
  funext i
  exact q i (f i) (s _ rfl)

theorem dormant (f : I → Bool) : old (mode R) (key I Y) (base Y f) :=
  ⟨⟨f,fun _ _ h => h,.inl fun _ h => h⟩,fun t => t _ (show key I Y (.inr none) from rfl)⟩

theorem plusMax {w : Option Y} (ok : ∀ y, w = some y → R f y) :
    maximal (mode R) (plus f w) := by
  constructor
  · refine ⟨f,?_,.inr ⟨w,.inr rfl,?_,ok⟩⟩
    · rintro i b (m|e)
      · exact m
      · cases e
    · rintro v (m|e)
      · exact False.elim m
      · exact Sum.inr.inj e
  · rintro T ⟨g,h,t⟩ s
    obtain rfl := fixes (f:=f) (fun x m => s x (.inl m)) h
    have a := s (.inr w) (.inr rfl)
    rcases t with e|⟨v,_,u,_⟩
    · exact (e _ a).elim
    rintro (⟨i,b⟩|y) m
    · exact .inl (h i b m)
    · exact .inr (congrArg Sum.inr ((u y m).trans (u _ a).symm))

theorem liftOld {S : SetOf (Atom I Y)} (h : maximal (mode R) S)
    (n : ¬S (.inr none)) : maximal (old (mode R) (key I Y)) S :=
  ⟨⟨h.1,fun t => n (t _ rfl)⟩,fun T m => h.2 T m.1⟩

theorem silent :
    maximal (old (mode R) (key I Y)) (base Y f) ↔ ∀ y, ¬R f y := by
  constructor
  · intro m y t
    have b := plusMax (R:=R) (f:=f) (w:=some y) (by rintro z e; cases e; exact t)
    have no : ¬plus f (some y) (.inr none) := by simp [plus,put,base]
    exact m.2 _ (liftOld b no).1 (fun _ q => .inl q) (.inr (some y)) (.inr rfl)
  · intro n
    refine ⟨dormant _,?_⟩
    rintro T ⟨⟨g,h,t⟩,a⟩ s
    obtain rfl := fixes s h
    rcases t with e|⟨w,v,_,u⟩
    · rintro (⟨i,b⟩|y) m
      · exact h i b m
      · exact False.elim (e _ m)
    · cases w with
      | none => exact (a (by rintro _ rfl; exact v)).elim
      | some y => exact (n y (u y rfl)).elim

theorem losses :
    loss (mode R) (key I Y) A ↔ ∃ f, (∀ y, ¬R f y) ∧ A = base Y f := by
  constructor
  · rintro ⟨m,no⟩
    obtain ⟨⟨f,h,t⟩,a⟩ := m.1
    rcases t with e|⟨w,v,u,q⟩
    · have s : sub A (base Y f) := by
        rintro (⟨i,b⟩|y) d
        · exact h i b d
        · exact False.elim (e _ d)
      have eq := antisym s (m.2 _ (dormant f) s)
      exact ⟨f,silent.mp (eq ▸ m),eq⟩
    · have b := plusMax q
      have s : sub A (plus f w) := by
        rintro (⟨i,c⟩|y) d
        · exact .inl (h i c d)
        · exact .inr (congrArg Sum.inr (u _ d))
      have miss : ¬plus f w (.inr none) := by
        rintro (d|g)
        · exact d
        · exact a (by rintro _ rfl; rw [g]; exact v)
      have eq := antisym s (m.2 _ (liftOld b miss).1 s)
      exact (no (eq.symm ▸ b)).elim
  · rintro ⟨f,h,rfl⟩
    refine ⟨silent.mpr h,fun m => ?_⟩
    have a := plusMax (R:=R) (f:=f) (w:=none) (by simp)
    exact m.2 _ a.1 (fun _ q => .inl q) (.inr none) (.inr rfl)

theorem births :
    birth (mode R) (key I Y) A ↔ ∃ f, A = plus f (none : Option Y) := by
  rw [birthIff]
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨f,h,u⟩ := m.1
    have a := t (.inr none) rfl
    rcases u with d|⟨w,_,v,_⟩
    · exact (d _ a).elim
    have s : sub A (plus f none) := by
      rintro (⟨i,b⟩|y) d
      · exact .inl (h i b d)
      · exact .inr (congrArg Sum.inr ((v _ d).trans (v _ a).symm))
    exact ⟨f,antisym s (m.2 _ (plusMax (by simp)).1 s)⟩
  · rintro ⟨f,rfl⟩
    refine ⟨plusMax (by simp),?_⟩
    rintro _ rfl
    exact .inr rfl

/- Inside a common new solution the upper constraints are downward closed.
   Consequently at most one old maximal solution can lie inside it. -/
open SignedRing SignedSeal
theorem uniqueOld {V : Type} {P T B C : SetOf V} {p n : Score V} {k r : Nat}
    (a : up p) (b : up n) (ok : ∀ x, T x → n T x ≤ r)
    (m : maximal (before P p n k r) B) (l : maximal (before P p n k r) C)
    (s : sub B T) (t : sub C T) : B = C := by
  have z : sub (union B C) T := fun x u => u.elim (s x) (t x)
  have w : before P p n k r (union B C) := by
    refine ⟨fun x u => u.elim (m.1.1 x) (l.1.1 x),fun x u => ⟨?_,
      Nat.le_trans (b _ _ z x) (ok x (z x u))⟩⟩
    rcases u with i|i
    · exact Nat.le_trans (m.1.2 x i).1 (a _ _ (fun _ v => .inl v) x)
    · exact Nat.le_trans (l.1.2 x i).1 (a _ _ (fun _ v => .inr v) x)
  exact antisym (fun x i => l.2 _ w (fun _ v => .inr v) x (.inl i))
    (fun x i => m.2 _ w (fun _ v => .inl v) x (.inr i))
end SignedQuant
