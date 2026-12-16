import MutualSupport

namespace MutualGap
open MutualSupport

variable {A D : Type}

structure CycleEdge (A : Type) where
  need : A → A → Prop
  sym : ∀ {i j}, need i j → need j i
  a : A
  b : A
  diff : a ≠ b
  uses : need a b

variable (C : CycleEdge A)

def marked (i j : A) := (i = C.a ∧ j = C.b) ∨ (i = C.b ∧ j = C.a)

def detour : Prop :=
  ∀ bit : A → Bool, (∀ i j, C.need i j → ¬ marked C i j → bit i = bit j) →
    bit C.a = bit C.b

abbrev Node (A D : Type) := A × Bool × D

def rel (x y : Node A D) :=
  C.need x.1 y.1 ∧ (x.2.1 ≠ y.2.1 ↔ marked C x.1 y.1)

theorem reverse {x y : Node A D} (e : rel C x y) : rel C y x := by
  refine ⟨C.sym e.1,?_⟩
  rw [ne_comm, e.2]
  unfold marked
  exact ⟨fun h => h.elim (fun p => .inr p.symm) (fun p => .inl p.symm),
    fun h => h.elim (fun p => .inr p.symm) (fun p => .inl p.symm)⟩

def before (D : Type) : Host (Node A D) A :=
  ⟨Prod.fst,C.need,rel C,reverse C⟩

def seed (i : A) (d : D) : Node A D := (i,false,d)

def after (d : D) : Host (Node A D) A where
  col := Prod.fst
  need := C.need
  adj x y := rel C x y ∨ (x = seed C.a d ∧ y = seed C.b d) ∨
    (x = seed C.b d ∧ y = seed C.a d)
  sym := by
    rintro x y (e|⟨p,q⟩|⟨p,q⟩)
    · exact Or.inl (reverse C e)
    · exact Or.inr (Or.inr ⟨q,p⟩)
    · exact Or.inr (Or.inl ⟨q,p⟩)

theorem frozen (d : D) (x : Node A D) :
    Live (before C D) x ∧ Live (after C d) x := by
  have witness (v : Node A D) (j : A) (n : C.need v.1 j) :
      ∃ w : Node A D, rel C v w ∧ w.1 = j := by
    by_cases m : marked C v.1 j
    · exact ⟨(j,!v.2.1,d),⟨n,iff_of_true (by change v.2.1 ≠ (!v.2.1); cases v.2.1 <;> decide) m⟩,rfl⟩
    · exact ⟨(j,v.2.1,d),⟨n,iff_of_false (fun h => h rfl) m⟩,rfl⟩
  constructor
  · refine ⟨fun _ => True,?_,trivial⟩
    intro v _ j n
    obtain ⟨w,e,c⟩ := witness v j n
    exact ⟨w,e,c,trivial⟩
  · refine ⟨fun _ => True,?_,trivial⟩
    intro v _ j n
    obtain ⟨w,e,c⟩ := witness v j n
    exact ⟨w,Or.inl e,c,trivial⟩

theorem empty (path : detour C) (f : A → Node A D) : ¬ Choice (before C D) f := by
  rintro ⟨c,e⟩
  have flip (i j) (n : C.need i j) :
      ((f i).2.1 ≠ (f j).2.1 ↔ marked C i j) := by
    have p := (show rel C (f i) (f j) from e i j n).2
    have col : ∀ a, (f a).1 = a := c
    rwa [col,col] at p
  apply (flip _ _ C.uses).mpr (Or.inl ⟨rfl,rfl⟩)
  exact path (fun i => (f i).2.1) (fun i j h t =>
    Classical.byContradiction (fun d => t ((flip i j h).mp d)))

theorem births (d : D) (f : A → D) (a : f C.a = d) (b : f C.b = d) :
    Choice (after C d) (fun i => seed i (f i)) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i j n
  by_cases p : marked C i j
  · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨by simp [a],by simp [b]⟩)
    · exact Or.inr (Or.inr ⟨by simp [b],by simp [a]⟩)
  · exact Or.inl ⟨n,iff_of_false (fun h => h rfl) p⟩

theorem distinct {f g : A → D} (p : f ≠ g) :
    (fun i => seed i (f i)) ≠ (fun i => seed i (g i)) := by
  intro h
  exact p (funext (fun i => congrArg (fun z : Node A D => z.2.2) (congrFun h i)))

end MutualGap
