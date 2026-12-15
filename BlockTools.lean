import Cone

namespace BlockTools
open Cone
variable {V W : Type} {k K : Nat} {P Q : V → Prop}

theorem weaken (le : k ≤ K) (h : Many K P) : Many k P := by
  obtain ⟨f,p,d⟩ := h
  exact ⟨fun i => f (Fin.castLE le i),fun i => p _,
    fun i j e => Fin.ext (congrArg (fun u : Fin K => u.val) (d _ _ e))⟩

theorem mono (f : ∀ v, P v → Q v) : Many k P → Many k Q := by
  rintro ⟨g,p,d⟩
  exact ⟨g,fun i => f _ (p i),d⟩

theorem push {Q : W → Prop} (f : V → W) (inj : ∀ i j, f i = f j → i = j)
    (h : ∀ i, P i → Q (f i)) : Many k P → Many k Q := by
  rintro ⟨g,p,d⟩
  exact ⟨fun i => f (g i),fun i => h _ (p i),fun i j e => d _ _ (inj _ _ e)⟩

theorem addOne (x : V) (h : Many k P) (n : ¬ P x) :
    Many (k+1) (fun y => y = x ∨ P y) := by
  obtain ⟨f,p,d⟩ := h
  refine ⟨Fin.cases x f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr (p i)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    · exact fun e => (n (e.symm ▸ p _)).elim
    · exact fun e => (n (e ▸ p _)).elim
    · exact d _ _

theorem bound {xs : List V} (h : Many k P) (cover : ∀ y, P y → y ∈ xs) :
    k ≤ xs.length := by
  classical
  induction k generalizing xs P with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨f,p,d⟩ := h
    have m := cover _ (p 0)
    have b : k ≤ (xs.erase (f 0)).length := by
      apply ih (P:=fun y => P y ∧ y ≠ f 0)
      · exact ⟨fun i => f i.succ,fun i => ⟨p _,fun e => Fin.succ_ne_zero i (d _ _ e)⟩,
          fun _ _ e => Fin.succ_inj.mp (d _ _ e)⟩
      · exact fun y q => (List.mem_erase_of_ne q.2).mpr (cover _ q.1)
    rw [List.length_erase_of_mem m] at b
    have : 0 < xs.length := List.length_pos_of_mem m
    omega

theorem finite (P : Fin K → Prop) (h : Many k P) : k ≤ K := by
  have b := bound (xs:=List.finRange K) h (by
    intro i _
    exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩)
  simpa using b

theorem single (x : V) (h : Many k P) (eq : ∀ y, P y → y = x) : k ≤ 1 :=
  bound (xs:=[x]) h fun y p => by simp [eq y p]

theorem empty (h : Many k P) (no : ∀ y, ¬ P y) : k ≤ 0 :=
  bound (xs:=[]) h fun _ p => (no _ p).elim

end BlockTools
