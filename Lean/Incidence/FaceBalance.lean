import FacePacking

namespace FaceBalance
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass Cone
open FaceBlocks (nil full)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C : Family V} {m k b : Nat}
  {x y : V} {A B : SetOf V}

theorem total (D : List V) (Ω : List (SetOf V)) (len : ∀ W, C W → num D W=m) :
    sum D (fun x => num Ω (pin C x))=num Ω C*m := by
  have h : fixed D C (nil V) m := fun _ v => ⟨fun _ e => e.elim,
    by rw [FaceBlocks.zero,Nat.zero_add,len _ v]⟩
  have z := balance D Ω h
  have e (x : V) : FaceMass.step C (nil V) x=pin C x := by funext T; simp [FaceMass.step,nil,pin]
  rw [funext e] at z; exact z

theorem move (o : Ground Ω) (h : num Ω (pin C y) < num Ω (pin C x)) :
    ∃ A, C A ∧ A x ∧ ¬A y ∧ ¬C (put (drop A x) y) := by
  apply Classical.byContradiction
  intro bad
  let f := fun A : SetOf V => if A y then A else put (drop A x) y
  have valid (A) (i : pin C x A) : pin C y (f A) ∧
      (if f A x then f A else put (drop (f A) y) x)=A := by
    by_cases j : A y
    · simp only [f,if_pos j,if_pos i.2]; exact ⟨⟨i.1,j⟩,trivial⟩
    have ne : x ≠ y := fun e => j (e ▸ i.2)
    have n : ¬put (drop A x) y x := fun h => h.elim (fun b => b.2 rfl) ne
    rw [show f A=put (drop A x) y from if_neg j,if_neg n]
    refine ⟨⟨Classical.byContradiction (fun t => bad ⟨A,i.1,i.2,j,t⟩),.inr rfl⟩,?_⟩
    apply antisym
    · exact fun _ t => t.elim (fun a => (a.1.resolve_right a.2).1) (fun e => e.symm ▸ i.2)
    intro v t
    by_cases e : v=x
    · exact .inr e
    exact .inl ⟨.inl ⟨t,e⟩,fun l => j (l ▸ t)⟩
  apply Nat.not_le.mpr h
  apply (many o).mp
  apply mapMany (fun A T => pin C x A ∧ f A=T) _ _ (enumerate o (pin C x))
  · exact fun _ t => ⟨_,(valid _ t).1,t,rfl⟩
  rintro A B T ⟨t,rfl⟩ ⟨u,e⟩
  have a := (valid B u).2
  rw [e] at a
  exact (valid A t).2.symm.trans a

theorem change (o : Ground Ω) (i : C A) (j : ¬C B) (z : V) :
    num Ω (pin (put (drop C A) B) z) + (if A z then 1 else 0) =
      num Ω (pin C z) + (if B z then 1 else 0) := by
  have left : num Ω (pin (put (drop C A) B) z) =
      num Ω (pin (drop C A) z) + (if B z then 1 else 0) := by
    by_cases t : B z
    · have e : pin (put (drop C A) B) z=put (pin (drop C A) z) B :=
        antisym (fun _ a => a.1.imp_left (fun v => ⟨v,a.2⟩))
          (fun _ a => a.elim (fun v => ⟨.inl v.1,v.2⟩) (fun l => ⟨.inr l,l.symm ▸ t⟩))
      rw [e,plus o _ (fun r => j r.1.1),if_pos t]
    have e : pin (put (drop C A) B) z=pin (drop C A) z :=
      antisym (fun _ a => ⟨a.1.resolve_right (fun e => t (e ▸ a.2)),a.2⟩)
        (fun _ a => ⟨.inl a.1,a.2⟩)
    rw [e,if_neg t,Nat.add_zero]
  have e : pin (drop C A) z=drop (pin C z) A := by funext v; simp [pin,drop,and_right_comm]
  rw [left,e]
  by_cases t : A z
  · have b := FaceRows.minus o (Z:=pin C z) (x:=A) ⟨i,t⟩
    rw [if_pos t]; omega
  have f : drop (pin C z) A=pin C z :=
    antisym (fun _ a => a.1) (fun _ a => ⟨a,fun l => t (l ▸ a.2)⟩)
  rw [f,if_neg t,Nat.add_zero]

theorem sumLess {f h : V → Nat} (i : y ∈ D) (l : f y < h y) (s : ∀ x, f x ≤ h x) :
    sum D f < sum D h := by
  induction D with
  | nil => cases i
  | cons x D ih =>
    rw [sum,sum]
    rcases List.mem_cons.mp i with rfl|j
    · exact Nat.add_lt_add_of_lt_of_le l (compare s)
    exact Nat.add_lt_add_of_le_of_lt (s _) (ih j)

theorem sumFixed (D : List V) (k : Nat) : sum D (fun _ => k) = D.length*k := by
  induction D with
  | nil => simp [sum]
  | cons x L ih => simp [sum,ih,Nat.succ_mul,Nat.add_comm]

theorem smooth {C : Family V} (g : Ground D) (o : Ground Ω) (len : ∀ W, C W → num D W=m)
    (s : D.length*k ≤ num Ω C*m) :
    ∃ H : Family V, num Ω H=num Ω C ∧ (∀ W, H W → num D W=m) ∧ ∀ x, k ≤ num Ω (pin H x) := by
  by_cases t : ∀ x, k ≤ num Ω (pin C x)
  · exact ⟨C,rfl,len,t⟩
  obtain ⟨y,low⟩ := Classical.not_forall.mp t
  have high : ∃ x, k < num Ω (pin C x) := by
    apply Classical.byContradiction
    intro no
    have z := sumLess (f:=fun x => num Ω (pin C x)) (h:=fun _ => k)
      (g.all y) (Nat.lt_of_not_ge low) (fun x => Nat.le_of_not_gt (fun a => no ⟨x,a⟩))
    rw [sumFixed,total D Ω len] at z
    omega
  obtain ⟨x,hi⟩ := high
  obtain ⟨A,j,i,n,v⟩ := move o (show num Ω (pin C y) < num Ω (pin C x) by omega)
  let B := put (drop A x) y
  let C' := put (drop C A) B
  have count : num Ω C'=num Ω C := by
    rw [show C'=put (drop C A) B from rfl,plus o _ (fun h => v h.1),FaceRows.minus o j]
  have len' : ∀ W, C' W → num D W=m := by
    rintro W (u|rfl)
    · exact len _ u.1
    change num D (put (drop A x) y)=m
    rw [plus g _ (fun h => n h.1),FaceRows.minus g i,len _ j]
  have dec : sum D (fun z => k-num Ω (pin C' z)) < sum D (fun z => k-num Ω (pin C z)) := by
    apply sumLess (g.all y)
    · have h := change o j v y
      change num Ω (pin C' y) + _ = _ at h
      rw [if_neg n,if_pos (show B y from .inr rfl)] at h
      omega
    intro z
    have h := change o j v z
    change num Ω (pin C' z) + _ = _ at h
    by_cases e : z=x
    · subst z; split at h <;> omega
    have a : A z → B z := fun r => .inl ⟨r,e⟩
    change num Ω (pin C' z) + (if A z then 1 else 0) =
      num Ω (pin C z) + (if B z then 1 else 0) at h
    split at h <;> split at h <;> first | omega | contradiction | exact absurd (a (by assumption)) (by assumption)
  rw [← count]
  exact smooth (C:=C') g o len' (by rw [count]; exact s)
termination_by sum D (fun z => k-num Ω (pin C z))
decreasing_by exact dec
end FaceBalance
