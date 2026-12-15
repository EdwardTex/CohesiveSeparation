import UniformChange

/- Intersection triangles use three distinct hyperedges, not r+1
   vertices. Count one unordered pair of companion edge identifiers. -/
namespace HyperTriangle
open Cone DeltaFamily BlockTools
variable {V W E : Type} {A B C : SetOf V} {k : Nat}
def meet (A B : SetOf V) := ∃ x, A x ∧ B x
def shared (A B C : SetOf V) := ∃ x, A x ∧ B x ∧ C x
def tri (A B C : SetOf V) := meet A B ∧ meet A C ∧ meet B C ∧ ¬shared A B C
def link (H : E → SetOf V) (S : SetOf E) (a : E) (p : SetOf E) :=
  ∃ b c, S b ∧ S c ∧ tri (H a) (H b) (H c) ∧ p = fun e => e = b ∨ e = c
def good (H : E → SetOf V) (P : SetOf E) (k : Nat) (S : SetOf E) :=
  sub S P ∧ ∀ a, S a → Many k (link H S a)
def level (H : E → SetOf V) (P : SetOf E) (k : Nat) (a : E) :=
  ∃ S, S a ∧ good H P k S

theorem distinct (h : tri A B C) : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  obtain ⟨⟨x,a,b⟩,⟨y,u,v⟩,_,n⟩ := h
  exact ⟨fun e => n ⟨y,u,e ▸ u,v⟩,fun e => n ⟨x,a,b,e ▸ a⟩,
    fun e => n ⟨x,a,b,e ▸ b⟩⟩

/- Only one pair of ordinary edges uses the extra tag of a switch.
   The tag already represents an intersection and is never shared by
   three distinct ordinary edges. -/
structure Tags (J : E → SetOf V) (H : E → SetOf (Sum V W)) (R : SetOf E) : Prop where
  base : ∀ a, R a → ∀ x, H a (.inl x) ↔ J a x
  redundant : ∀ a b, R a → R b → a ≠ b → ∀ w,
    H a (.inr w) → H b (.inr w) → meet (J a) (J b)
  pair : ∀ a b c, R a → R b → R c → a ≠ b → a ≠ c → b ≠ c → ∀ w,
    H a (.inr w) → H b (.inr w) → ¬H c (.inr w)

variable {J : E → SetOf V} {H : E → SetOf (Sum V W)} {R S P : SetOf E} {a b c : E}

theorem exact (t : Tags J H R) (u : R a) (v : R b) (w : R c) :
    tri (H a) (H b) (H c) ↔ tri (J a) (J b) (J c) := by
  have adj {i j} (p : R i) (q : R j) (n : i ≠ j) :
      meet (H i) (H j) ↔ meet (J i) (J j) := by
    constructor
    · rintro ⟨x|y,l,m⟩
      · exact ⟨x,(t.base _ p _).mp l,(t.base _ q _).mp m⟩
      exact t.redundant _ _ p q n y l m
    · rintro ⟨x,l,m⟩
      exact ⟨.inl x,(t.base _ p _).mpr l,(t.base _ q _).mpr m⟩
  constructor
  · intro h
    obtain ⟨i,j,d⟩ := distinct h
    refine ⟨(adj u v (fun e => i (e ▸ rfl))).mp h.1,
      (adj u w (fun e => j (e ▸ rfl))).mp h.2.1,
      (adj v w (fun e => d (e ▸ rfl))).mp h.2.2.1,?_⟩
    rintro ⟨x,p,q,r⟩
    exact h.2.2.2 ⟨.inl x,(t.base _ u _).mpr p,(t.base _ v _).mpr q,(t.base _ w _).mpr r⟩
  · intro h
    obtain ⟨i,j,d⟩ := distinct h
    have l : a ≠ b := fun e => i (congrArg J e)
    have m : a ≠ c := fun e => j (congrArg J e)
    have n : b ≠ c := fun e => d (congrArg J e)
    refine ⟨(adj u v l).mpr h.1,(adj u w m).mpr h.2.1,(adj v w n).mpr h.2.2.1,?_⟩
    rintro ⟨x|y,p,q,r⟩
    · exact h.2.2.2 ⟨x,(t.base _ u _).mp p,(t.base _ v _).mp q,(t.base _ w _).mp r⟩
    exact t.pair _ _ _ u v w l m n y p q r

theorem restrict (t : Tags J H R) (s : sub S R) :
    good H P k S ↔ good J (fun x => P x ∧ R x) k S := by
  have eq (x) (p : S x) : link H S x = link J S x := by
    funext pair
    apply propext
    constructor
    · rintro ⟨b,c,u,v,h,l⟩; exact ⟨b,c,u,v,(exact t (s _ p) (s _ u) (s _ v)).mp h,l⟩
    · rintro ⟨b,c,u,v,h,l⟩; exact ⟨b,c,u,v,(exact t (s _ p) (s _ u) (s _ v)).mpr h,l⟩
  constructor
  · rintro ⟨l,g⟩
    exact ⟨fun x p => ⟨l _ p,s _ p⟩,fun x p => eq x p ▸ g x p⟩
  · rintro ⟨l,g⟩
    exact ⟨fun x p => (l _ p).1,fun x p => (eq x p).symm ▸ g x p⟩

def thin (H : E → SetOf V) (R : SetOf E) (rank : E → Nat) (k : Nat) :=
  ∀ i, ¬R i → ¬Many k (link H (fun j => R j ∨ rank i ≤ rank j) i)

theorem prune {L : E → SetOf V} {rank : E → Nat} (g : good L P k S) (l : thin L R rank k) : sub S R := by
  intro i u
  induction i using (measure rank).wf.induction with
  | h i ih =>
    apply Classical.byContradiction
    intro n
    have f (j) (v : S j) : R j ∨ rank i ≤ rank j :=
      Classical.or_iff_not_imp_left.mpr fun p =>
        Nat.le_of_not_gt fun h => p (ih j h v)
    apply l i n
    refine mono ?_ (g.2 i u)
    rintro _ ⟨b,c,s,r,q,e⟩
    exact ⟨b,c,f b s,f c r,q,e⟩

theorem transfer {rank : E → Nat} (t : Tags J H R) (l : thin H R rank k) (i : E) :
    level H P k i ↔ level J (fun x => P x ∧ R x) k i := by
  constructor
  · rintro ⟨Y,u,g⟩
    exact ⟨Y,u,(restrict t (prune g l)).mp g⟩
  · rintro ⟨Y,u,g⟩
    exact ⟨Y,u,(restrict t (fun x p => (g.1 x p).2)).mpr g⟩

/- A facet copy reaches exactly the original two endpoints, except
   for a tag shared with one distinguished pair. This deletes that
   pair from its link. -/
theorem mask {D X Y : SetOf V}
    (l : meet D X ↔ meet A X) (r : meet D Y ↔ meet A Y)
    (m : shared D X Y ↔ shared A X Y ∨ (X = B ∧ Y = C) ∨ (X = C ∧ Y = B)) :
    tri D X Y ↔ tri A X Y ∧ ¬(X = B ∧ Y = C) ∧ ¬(X = C ∧ Y = B) := by
  unfold tri
  rw [l,r,m]; grind
end HyperTriangle
