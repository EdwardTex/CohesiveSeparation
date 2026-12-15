import Incidence
import FrozenBound

namespace FaceCount
open DeltaFamily Mass Cone
open scoped Classical
variable {V : Type} {D : List V} {A B X Y : SetOf V} {r s k : Nat}

structure Ground (D : List V) : Prop where
  nd : D.Nodup
  all : ∀ x, x ∈ D

theorem gap (h : num D A < num D B) : ∃ x, B x ∧ ¬A x := by
  apply Classical.byContradiction
  intro n
  exact Nat.not_le.mpr h (Mass.mono D fun x _ p => Classical.byContradiction fun b => n ⟨x,p,b⟩)

theorem plus (d : Ground D) (A : SetOf V) {x : V} (h : ¬A x) :
    num D (put A x) = num D A + 1 := by
  have v := FrozenBound.minus d.nd (put A x) x (d.all x) (.inr rfl)
  have u : (fun z => put A x z ∧ z ≠ x) = A := by
    apply antisym
    · exact fun _ p => p.1.resolve_right p.2
    · exact fun _ p => ⟨.inl p,fun e => h (e ▸ p)⟩
  rw [u] at v
  exact v.symm

theorem fill (d : Ground D) {A B : SetOf V} (a : sub A B) (l : num D A ≤ r) (h : r ≤ num D B) :
    ∃ X, sub A X ∧ sub X B ∧ num D X = r := by
  by_cases b : num D A = r
  · exact ⟨A,reflSub _,a,b⟩
  obtain ⟨x,p,n⟩ := gap (show num D A < num D B by omega)
  have e := plus d A n
  obtain ⟨X,u,v,t⟩ := fill d (A:=put A x) (fun _ q => q.elim (a _) (fun g => g.symm ▸ p))
    (by omega) h
  exact ⟨X,fun y j => u y (.inl j),v,t⟩
termination_by r - num D A

def rest (B A : SetOf V) : SetOf V := fun x => B x ∧ ¬A x

theorem splitSize (D : List V) (h : sub A B) : num D B = num D A + num D (rest B A) := by
  apply Nat.le_antisymm
  · apply Mass.union D; intro x _ p; by_cases q : A x
    · exact .inl q
    · exact .inr ⟨p,q⟩
  · exact Mass.disj D (fun _ _ u v => v.2 u) (fun _ _ => h _) (fun _ _ u => u.1)

/- Embed all subsets simultaneously. This avoids a binomial library. -/
theorem embed (d : Ground D) {A B : SetOf V} (le : num D A ≤ num D B) :
    ∃ f : SetOf V → SetOf V, (∀ S, sub S A → sub (f S) B ∧ num D (f S) = num D S) ∧
      ∀ S T, sub S A → sub T A → f S = f T → S = T := by
  by_cases e : ∃ x, A x
  · obtain ⟨x,u⟩ := e
    have i := Mass.one (d.all x) u
    obtain ⟨y,v⟩ : ∃ y, B y := by
      obtain ⟨z,h⟩ := List.exists_mem_of_length_pos (Nat.le_trans i le :
        0 < (MoonBound.inside D B).length)
      exact ⟨z,(Mass.mem.mp h).2⟩
    have a : num D (drop A x) + 1 = num D A := FrozenBound.minus d.nd _ _ (d.all x) u
    have b : num D (drop B y) + 1 = num D B := FrozenBound.minus d.nd _ _ (d.all y) v
    obtain ⟨f,h,g⟩ := embed d (A:=drop A x) (B:=drop B y) (by omega)
    let F := fun S : SetOf V => fun z => f (drop S x) z ∨ (S x ∧ z = y)
    have m {S} (p : sub S A) : sub (drop S x) (drop A x) :=
      fun z t => ⟨p z t.1,t.2⟩
    have out {S} (p : sub S A) : ¬f (drop S x) y :=
      fun j => ((h _ (m p)).1 _ j).2 rfl
    refine ⟨F,?_,?_⟩
    · intro S p
      obtain ⟨c,n⟩ := h _ (m p)
      refine ⟨fun z t => t.elim (fun q => (c _ q).1) (fun q => q.2.symm ▸ v),?_⟩
      by_cases w : S x
      · have t : F S = put (f (drop S x)) y := by funext z; simp [F,DeltaFamily.put,w]
        rw [t,plus d _ (out p),n]
        exact FrozenBound.minus d.nd _ _ (d.all x) w
      · have t : F S = f (drop S x) := by simp [F,w]
        have q : drop S x = S := antisym (fun _ l => l.1) (fun _ l => ⟨l,fun a => w (a ▸ l)⟩)
        rw [t,n,q]
    · intro S T p q t
      have e : drop S x = drop T x := by
        apply g _ _ (m p) (m q)
        funext z
        by_cases u : z = y
        · subst z; exact propext (iff_of_false (out p) (out q))
        · simpa [F,u] using congrFun t z
      funext z
      by_cases w : z = x
      · subst z; simpa [F,out p,out q] using congrFun t y
      · simpa [drop,w] using congrFun e z
  · have n : ∀ S, sub S A → ∀ x, ¬S x := fun _ p x w => e ⟨x,p _ w⟩
    exact ⟨id,fun _ p => ⟨fun x j => (n _ p x j).elim,rfl⟩,fun _ _ _ _ h => h⟩
termination_by num D A

def room (D : List V) (s k : Nat) (A X : SetOf V) :=
  Many k (fun W => sub X W ∧ sub W A ∧ num D W = s)

/-- Transfer a support certificate between complete blocks. -/
theorem transport (d : Ground D) (x : sub X A) (y : sub Y B)
    (eq : num D X = num D Y) (le : num D A ≤ num D B)
    (h : room D s k A X) : room D s k B Y := by
  have u := splitSize D x
  have v := splitSize D y
  obtain ⟨f,t,g⟩ := embed d (A:=rest A X) (B:=rest B Y) (by omega)
  have incl {W} (w : sub W A) : sub (rest W X) (rest A X) :=
    fun z p => ⟨w z p.1,p.2⟩
  have back {W} (w : sub W A) :
      rest (DeltaFamily.union Y (f (rest W X))) Y = f (rest W X) := by
    apply antisym
    · exact fun _ p => p.1.resolve_left p.2
    · exact fun _ p => ⟨.inr p,((t _ (incl w)).1 _ p).2⟩
  obtain ⟨w,p,i⟩ := h
  refine ⟨fun j => DeltaFamily.union Y (f (rest (w j) X)),?_,?_⟩
  · intro j
    obtain ⟨b,a,n⟩ := p j
    obtain ⟨c,m⟩ := t _ (incl a)
    have l : sub Y (DeltaFamily.union Y (f (rest (w j) X))) := fun _ h => .inl h
    refine ⟨l,fun z q => q.elim (y z) (fun e => (c z e).1),?_⟩
    rw [splitSize D l,back a,m,←eq,←splitSize D b,n]
  · intro j l e
    have a := (p j).2.1
    have b := (p l).2.1
    have r := congrArg (fun S => rest S Y) e
    dsimp only at r
    rw [back a,back b] at r
    have m := g _ _ (incl a) (incl b) r
    apply i
    funext z
    by_cases u : X z
    · exact propext (iff_of_true ((p j).1 z u) ((p l).1 z u))
    · simpa [rest,u] using congrFun m z
end FaceCount
