import NetDelta
import LossSAT

/- A second block meets the assignment gadget only on x,y.
   Reversing an arc keeps this block intact. A sign change splits
   its full clique into the two endpoint-deleted faces. -/
namespace FlipSAT
open NetDelta DeltaFamily LossSAT Point
variable {V W : Type} {E A : SetOf V} {S : SetOf (Sum V W)}
    {P Q : Family V} {R U : Family (Sum V W)}

def main (A : SetOf V) : SetOf (Sum V W)
  | .inl a => A a
  | .inr _ => False
def block (E : SetOf V) : SetOf (Sum V W)
  | .inl a => E a
  | .inr _ => True
def join (P : Family V) (R : Family (Sum V W)) : Family (Sum V W) :=
  fun S => (∃ A, P A ∧ S = main A) ∨ R S
def full (E : SetOf V) : Family (Sum V W) := fun S => sub S (block E)
def split (E : SetOf V) : Family (Sum V W) :=
  fun S => full E S ∧ ¬sub (main E) S

theorem compare {A B : SetOf V} : sub (main (W:=W) A) (main B) ↔ sub A B :=
  ⟨fun h a => h (.inl a),fun h => by rintro (a|b) u; exact h _ u; exact False.elim u⟩

theorem inject {A B : SetOf V} (h : main (W:=W) A = main B) : A = B :=
  antisym ((compare (W:=W)).mp (by rw [h]; exact reflSub _)) ((compare (W:=W)).mp (by rw [h]; exact reflSub _))

theorem interior (r : ∀ T, R T → full E T) (a : ¬sub A E) :
    maximal (join P R) (main A) ↔ maximal P A := by
  have n (T) (h : R T) (s : sub (main A) T) : False :=
    a (fun z m => r T h (.inl z) (s _ m))
  constructor
  · intro h
    obtain ⟨B,p,e⟩ := h.1.resolve_right (fun t => n _ t (reflSub _))
    refine ⟨inject e ▸ p,fun C q s => (compare (W:=W)).mp ?_⟩
    exact h.2 _ (.inl ⟨C,q,rfl⟩) (compare.mpr s)
  · intro h
    refine ⟨.inl ⟨A,h.1,rfl⟩,?_⟩
    rintro T (⟨B,p,rfl⟩|q) s
    · exact compare.mpr (h.2 _ p (compare.mp s))
    · exact (n _ q s).elim

theorem outside (r : ∀ T, R T → full E T) (u : ∀ T, U T → full E T)
    (h : ¬full E S) : change (join P R) (join Q U) S ↔
      ∃ A, change P Q A ∧ S = main A := by
  have a {B : SetOf V} (e : S = main B) : ¬sub B E := by
    intro w
    apply h
    rw [e]
    rintro (x|y) m
    · exact w _ m
    · trivial
  constructor
  · intro l
    obtain ⟨B,_,e⟩ := l.1.1.resolve_right (fun q => h (r _ q))
    have t := a e
    subst S
    exact ⟨B,⟨(interior r t).mp l.1,fun v => l.2 ((interior u t).mpr v)⟩,rfl⟩
  · rintro ⟨B,l,e⟩
    have t := a e
    subst S
    exact ⟨(interior r t).mpr l.1,fun v => l.2 ((interior u t).mp v)⟩

theorem fullMax (h : full E S) (w : W) :
    maximal (join P (full E)) S ↔ S = block E := by
  constructor
  · intro m
    exact antisym h (m.2 _ (.inr (reflSub _)) h)
  · rintro rfl
    refine ⟨.inr (reflSub _),?_⟩
    rintro T (⟨_,_,rfl⟩|a) u
    · exact False.elim (u (.inr w) trivial)
    exact a

variable {I C : Type} {F : Formula I C} {X : SetOf (Sum (Point I C) W)}
def before (F : Formula I C) : Family (Sum (Point I C) W) :=
  join (old (valid F) ends) (full ends)
def after (F : Formula I C) (flipSign : Bool) : Family (Sum (Point I C) W) :=
  join (valid F) (if flipSign then split ends else full ends)

theorem losses (b : Bool) (i : I) (w : W) :
    change (before F) (after F b) X ↔
    (b = true ∧ X = block ends) ∨
      ∃ f, Sat F f ∧ X = main (drop (sheet f) y) := by
  have r : ∀ T : SetOf (Sum (Point I C) W),
      (if b then split ends else full ends) T → full ends T := by
    cases b <;> simp [split]; exact fun _ a _ => a
  by_cases h : full ends X
  · have n (f : I → Bool) : X ≠ main (drop (sheet f) y) := by
      intro e
      have t := h (.inl (lit i (f i))) (e.symm ▸
        (show main (W:=W) (drop (sheet f) y) (.inl (lit i (f i))) from ⟨rfl,by simp⟩))
      simp [block,ends] at t
    constructor
    · intro l
      have a := (fullMax h w).mp l.1
      refine .inl ⟨?_,a⟩
      cases b
      · exact False.elim (l.2 ((fullMax h w).mpr a))
      · rfl
    · rintro (⟨rfl,rfl⟩|⟨f,_,e⟩)
      · refine ⟨(fullMax h w).mpr rfl,fun m => ?_⟩
        rcases m.1 with ⟨A,_,e⟩|p
        · have u : main A (.inr w) := e ▸ (show block (ends (I:=I) (C:=C)) (.inr w) from trivial)
          exact u
        · change split ends _ at p
          apply p.2
          rintro (a|z) t
          · exact t
          · trivial
      · exact (n f e).elim
  · unfold before after
    rw [outside (fun _ t => t) r h]
    constructor
    · rintro ⟨A,l,e⟩
      obtain ⟨f,v,rfl⟩ := LossSAT.losses.mp l
      exact .inr ⟨f,v,e⟩
    · rintro (⟨_,rfl⟩|⟨f,v,e⟩)
      · exact (h (reflSub _)).elim
      exact ⟨_,LossSAT.losses.mpr ⟨f,v,rfl⟩,e⟩
end FlipSAT
