import DeltaFamily

namespace SparseHistory
open DeltaFamily
variable {V : Type} {P : Family V} {E : SetOf V}

theorem code (p n : Nat) (pos : 0 < p) :
    ∃ f : Fin (p^n) → Fin n → Fin p, ∀ i j, f i = f j → i = j := by
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,fun i j _ => Fin.ext ?_⟩
    have a := i.isLt
    have b := j.isLt
    simp only [Nat.pow_zero] at a b
    omega
  | succ n ih =>
    obtain ⟨g,inj⟩ := ih
    have bound (i : Fin (p^(n+1))) : i.val / p < p^n :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by rw [← Nat.pow_succ]; exact i.isLt)
    let rest := fun i => g ⟨_,bound i⟩
    refine ⟨fun i => Fin.cases ⟨_,Nat.mod_lt i.val pos⟩ (rest i),?_⟩
    intro i j eq
    have head : i.val % p = j.val % p := by
      have w := congrArg (fun h => (h 0 : Fin p).val) eq
      simpa using w
    have tail : rest i = rest j := by
      funext k
      simpa using congrFun eq k.succ
    have same : i.val / p = j.val / p := congrArg Fin.val (inj _ _ tail)
    apply Fin.ext
    have w := Nat.mod_add_div i.val p
    rw [head,same] at w
    exact w.symm.trans (Nat.mod_add_div j.val p)

-- When the earliest selected edit arrives, omit one point per
-- remaining record. Different choices force distinct maximal faces.
theorem separate {p n : Nat} (pos : 0 < p)
    (v : Fin n → Fin p → V)
    (blocked : ∀ S, P S → ∀ i, ¬∀ j, S (v i j))
    (complete : ∀ a : Fin n → Fin p, ∃ S, maximal P S ∧ sub E S ∧
      ∀ i j, j ≠ a i → S (v i j)) :
    ∃ out : Fin (p^n) → SetOf V, (∀ i, birth P E (out i)) ∧
      ∀ i j, out i = out j → i = j := by
  obtain ⟨g,inj⟩ := code p n pos
  let F := fun i => Classical.choose (complete (g i))
  have ok := fun i => Classical.choose_spec (complete (g i))
  refine ⟨F,fun i => birthIff.mpr ⟨(ok i).1,(ok i).2.1⟩,?_⟩
  intro i j eq
  apply inj
  funext k
  apply Classical.byContradiction
  intro ne
  apply blocked (F i) (ok i).1.1 k
  intro l
  by_cases h : l = g i k
  · rw [eq]
    exact (ok j).2.2 k l (h ▸ ne)
  exact (ok i).2.2 k l h

-- Greedy selection from a conflict graph, charging the deleted
-- neighbourhood (including the selected record) at each step.
theorem pack {A : Type} (bad : A → A → Bool) (d : Nat)
    (xs : List A) (self : ∀ a, bad a a)
    (deg : ∀ a, (xs.filter (bad a)).length ≤ d) :
    ∃ ys : List A, (∀ a, a ∈ ys → a ∈ xs) ∧
      ys.Pairwise (fun a b => bad a b = false) ∧ xs.length ≤ d*ys.length := by
  induction xs using WellFounded.induction (measure (fun t : List A => t.length)).wf with
  | h xs ih =>
    cases xs with
    | nil => exact ⟨[],by simp⟩
    | cons a l =>
      let tail := l.filter (fun x => !(bad a x))
      have len : tail.length < (a::l).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have degree : ∀ b, (tail.filter (bad b)).length ≤ d := by
        intro b
        have sub : tail.Sublist (a::l) :=
          List.filter_sublist.cons a
        exact Nat.le_trans (sub.filter (bad b)).length_le (deg b)
      obtain ⟨ys,m,p,b⟩ := ih tail len degree
      refine ⟨a::ys,?_,List.pairwise_cons.mpr ⟨?_,p⟩,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|e
        · simp
        exact List.mem_cons_of_mem _ (List.mem_filter.mp (m z e)).1
      · intro z hz
        simpa using (List.mem_filter.mp (m z hz)).2
      have s := deg a
      simp only [List.filter_cons, self, if_true, List.length_cons] at s
      have split : (l.filter (bad a)).length + tail.length = l.length := by
        unfold tail
        clear ih len degree m p b s deg
        induction l with
        | nil => rfl
        | cons x l ih => cases h : bad a x <;> simp [h] <;> omega
      rw [List.length_cons, List.length_cons, Nat.mul_succ]
      omega

end SparseHistory
