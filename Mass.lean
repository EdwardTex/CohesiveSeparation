import FullTwo
open Pivot FivePoint MoonBound
open scoped Classical
namespace Mass
variable {V : Type}

noncomputable def num (D : List V) (P : V → Prop) := (inside D P).length
@[simp] theorem mem {D : List V} {P : V → Prop} {x : V} : x ∈ inside D P ↔ x ∈ D ∧ P x := by
  simp [inside]

variable {D : List V} {P Q R : V → Prop}
theorem mono (D : List V) (h : ∀ x ∈ D, P x → Q x) : num D P ≤ num D Q := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have t := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    have b := h x (by simp)
    by_cases p : P x <;> by_cases q : Q x <;>
      simp [num,inside,p,q] at t ⊢ <;> first | omega | exact (q (b p)).elim

theorem union (D : List V) (h : ∀ x ∈ D, P x → Q x ∨ R x) :
    num D P ≤ num D Q + num D R := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have t := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    have b := h x (by simp)
    by_cases p : P x <;> by_cases q : Q x <;> by_cases r : R x <;>
      simp [num,inside,p,q,r] at t b ⊢ <;> omega

theorem disj (D : List V) (h : ∀ x ∈ D, P x → Q x → False)
    (i : ∀ x ∈ D, P x → R x) (j : ∀ x ∈ D, Q x → R x) :
    num D P + num D Q ≤ num D R := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have t := ih (fun y m => h y (List.mem_cons_of_mem _ m))
      (fun y m => i y (List.mem_cons_of_mem _ m)) (fun y m => j y (List.mem_cons_of_mem _ m))
    have b := h x (by simp)
    have c := i x (by simp)
    have d := j x (by simp)
    by_cases p : P x <;> by_cases q : Q x <;> by_cases r : R x <;>
      simp [num,inside,p,q,r] at t b c d ⊢ <;> omega

theorem one {x : V} (m : x ∈ D) (p : P x) : 1 ≤ num D P :=
  List.length_pos_of_mem (mem.mpr ⟨m,p⟩ : x ∈ inside D P)
theorem strict {x : V} (m : x ∈ D) (q : Q x) (p : ¬P x) (h : ∀ z ∈ D, P z → Q z) :
    num D P + 1 ≤ num D Q :=
  Nat.le_trans (Nat.add_le_add_left (one m (show (fun z => z=x) x from rfl)) _)
    (disj D (by rintro z _ t rfl; contradiction) h (by rintro z _ rfl; exact q))

theorem fullMass (D : List V) (p : ∀ x ∈ D, P x) : num D P = D.length := by
  unfold num inside
  rw [List.filter_eq_self.mpr (fun x m => decide_eq_true (p x m))]

theorem maxMass (D : List V) (P : V → Prop) : num D P ≤ D.length :=
  List.filter_sublist.length_le

theorem cardList {W : List V} (nd : W.Nodup) (sub : W ⊆ D)
    (p : ∀ x ∈ W, P x) : W.length ≤ num D P := by
  suffices h : ∀ l : List V, l.Nodup → l ⊆ D → l.length ≤ num D (fun x => x ∈ l) from
    Nat.le_trans (h W nd sub) (mono D fun x _ m => p x m)
  intro l n s
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have a := List.nodup_cons.mp n
    have t := ih a.2 (fun {_} m => s (List.mem_cons_of_mem _ m))
    exact Nat.le_trans (Nat.succ_le_succ t)
      (strict (s (by simp)) (by simp) a.1 (fun z _ m => List.mem_cons_of_mem _ m))

theorem solo {x : V} (nd : D.Nodup) (q : ∀ z ∈ D, P z → z=x) : num D P ≤ 1 := by
  induction D with
  | nil => exact Nat.zero_le 1
  | cons y ys ih =>
    have a := List.nodup_cons.mp nd
    by_cases p : P y
    · have e : inside ys P = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z m
        obtain ⟨u,b⟩ := mem.mp m
        have f := (q y (by simp) p).trans (q z (List.mem_cons_of_mem _ u) b).symm
        exact a.1 (f ▸ u)
      change ys.filter _ = [] at e
      simp [num,inside,p,e]
    simpa [num,inside,p] using ih a.2 (fun z h => q z (List.mem_cons_of_mem _ h))

theorem massCover {T : Type} (D : List V) (W : List T) (p : V → Prop) (f : T → V → Prop)
    (hit : ∀ x ∈ D, p x → ∃ z ∈ W, f z x)
    {k : Nat} (h : ∀ z ∈ W, num D (fun x => p x ∧ f z x) ≤ k) :
    num D p ≤ W.length*k := by
  induction W generalizing p with
  | nil =>
    have t : inside D p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      obtain ⟨a,b⟩ := mem.mp m
      simpa using hit x a b
    simp [num,t]
  | cons z zs ih =>
    have i := ih (fun x => p x ∧ ¬ f z x) (by
      intro x m a
      obtain ⟨y,b,c⟩ := hit x m a.1
      rcases List.mem_cons.mp b with rfl|t
      · exact (a.2 c).elim
      exact ⟨y,t,c⟩) (fun y m => Nat.le_trans (mono D (fun _ _ a => ⟨a.1.1,a.2⟩))
        (h y (List.mem_cons_of_mem _ m)))
    rw [List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (union D (fun x _ a => by
      by_cases t : f z x
      · exact Or.inr ⟨a,t⟩
      exact Or.inl ⟨a,t⟩)) (Nat.add_le_add i (h z (by simp)))

variable {A : Graph V} {L : Family V}
def IsFam (A : Graph V) (D : List V) (L : Family V) :=
  L.Nodup ∧ ∀ S ∈ L, MIS A (fun x => x ∈ D) S
noncomputable def cn (D : List V) (A : Graph V) (x : V) := num D (Near A x)
theorem self {x : V} (A : Graph V) (m : x ∈ D) : 1 ≤ cn D A x := one m (.inl rfl)
theorem total (a : Simple A) (f : IsFam A D L) : L.length ≤ g D.length :=
  bound a _ (fun _ => Iff.rfl) _ f.1 f.2

-- A set of fixed coordinates in a family of independent dominating sets.
theorem mask (a : Simple A) (f : IsFam A D L) (P : (V → Prop) → Prop)
    (Q : V → Prop) {k : Nat} (sz : k ≤ num D Q)
    (fix : ∀ S ∈ L, P S → ∀ T ∈ L, P T → ∀ x ∈ D, Q x → (S x ↔ T x)) :
    num L P ≤ g (D.length-k) := by
  let F := inside L P
  let U := fun z => z ∈ D ∧ ¬Q z ∧ ∀ S ∈ F, ∀ w, Q w → S w → ¬A w z
  let r := fun S : V → Prop => fun z => S z ∧ ¬Q z
  have m : ∀ z, U z → z ∈ inside D (fun z => ¬Q z) :=
    fun z t => mem.mpr ⟨t.1,t.2.1⟩
  have w := splitLen D Q
  unfold num at sz
  apply Nat.le_trans _ (up (show (inside D (fun z => ¬Q z)).length ≤ D.length-k by omega))
  apply project (f.1.sublist List.filter_sublist) (restrictCap a m) r
  · intro S s
    have g := f.2 _ (mem.mp s).1
    refine ⟨?_,fun x y i j => g.2.1 x y i.1 j.1,?_⟩
    · intro z hz
      refine ⟨g.1 _ hz.1,hz.2,?_⟩
      intro T t v b u
      have c := (fix T (mem.mp t).1 (mem.mp t).2 S (mem.mp s).1 (mem.mp s).2 v
        ((f.2 T (mem.mp t).1).1 v u) b).mp u
      exact g.2.1 v z c hz.1
    · intro z h
      rcases g.2.2 z h.1 with t|⟨y,p,q⟩
      · exact .inl ⟨t,h.2.1⟩
      exact .inr ⟨y,⟨p,fun j => h.2.2 S s y j p (a.sym _ _ q)⟩,q⟩
  · intro S s T t e
    funext x; apply propext
    by_cases b : Q x
    · by_cases v : x ∈ D
      · exact fix S (mem.mp s).1 (mem.mp s).2 T (mem.mp t).1 (mem.mp t).2 x v b
      exact iff_of_false (fun j => v ((f.2 _ (mem.mp s).1).1 x j))
        (fun j => v ((f.2 _ (mem.mp t).1).1 x j))
    simpa [r,b] using congrFun e x

theorem sel {S : V → Prop} (f : IsFam A D L) (m : S ∈ L) {x z : V} (sx : S x)
    (e : Near A x z) : S z ↔ z=x :=
  ⟨fun sz => e.elim Eq.symm (fun p => ((f.2 S m).2.1 x z sx sz p).elim),by rintro rfl; exact sx⟩
theorem take (a : Simple A) (f : IsFam A D L) {x : V} {k : Nat}
    (h : k ≤ cn D A x) : num L (fun S => S x) ≤ g (D.length-k) :=
  mask a f _ _ h fun _ m s _ n t _ _ z => (sel f m s z).trans (sel f n t z).symm

theorem split (L : Family V) (p : (V → Prop) → Prop) :
    L.length = num L p + num L (fun S => ¬p S) := (splitLen _ _).symm

theorem point (a : Simple A) (f : IsFam A D L) {x : V} (m : x ∈ D) {k : Nat}
    (h : k ≤ cn D A x) : L.length ≤ g (D.length-1)+g (D.length-k) := by
  rw [Nat.add_comm,split L (fun S => S x)]
  exact Nat.add_le_add (take a f h) (mask a f _ (fun z => z=x) (one m rfl)
    (by rintro S _ p T _ q _ _ rfl; exact iff_of_false p q))
end Mass
