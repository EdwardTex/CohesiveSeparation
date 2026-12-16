import BlockTools

namespace ProbeCount

-- A self-contained polynomial bound for fixed q. Rows are ordered by
-- scale. Jump to a hit in the query and continue strictly past that rank.
-- The external skew set-pair inequality gives the stronger uniform bound.
variable (row : Nat → List Nat)

def reachable : Nat → Nat → List Nat
  | 0, _ => []
  | q+1, d => (row d).flatMap fun k => k :: reachable q (k+1)

theorem flatBound (xs : List Nat) (f : Nat → List Nat)
    (n : Nat) (size : ∀ k, (f k).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := size a
    omega

theorem budget (u : Nat) (cap : ∀ i, (row i).length ≤ u) (q d : Nat) :
    (reachable row q d).length + 1 ≤ (u+1)^q := by
  induction q generalizing d with
  | zero => simp [reachable]
  | succ q ih =>
    simp only [reachable]
    have b := flatBound (row d) (fun k => k :: reachable row q (k+1))
      ((u+1)^q) (fun k => by simpa using ih (k+1))
    have c := Nat.mul_le_mul_right ((u+1)^q) (cap d)
    have z : 0 < (u+1)^q := Nat.pow_pos (by omega)
    rw [Nat.pow_succ, Nat.mul_comm _ (u+1), Nat.succ_mul]
    omega

theorem trace (q d i : Nat) (le : d ≤ i) (query : List Nat)
    (small : query.length ≤ q)
    (hit : ∀ s, d ≤ s → s ≤ i → ∃ k, k ∈ row s ∧ k ∈ query ∧ s ≤ k ∧ k ≤ i) :
    i ∈ reachable row q d := by
  induction q generalizing d query with
  | zero =>
    obtain ⟨k,_,h,_⟩ := hit d (by omega) le
    have l := List.length_pos_of_mem h
    omega
  | succ q ih =>
    obtain ⟨k,p,h,t,b⟩ := hit d (by omega) le
    rw [reachable,List.mem_flatMap]
    refine ⟨k,p,List.mem_cons.mpr ?_⟩
    by_cases e : i = k
    · exact .inl e
    refine .inr (ih (k+1) (by omega) (query.erase k) ?_ ?_)
    · rw [List.length_erase_of_mem h]; omega
    intro s a c
    obtain ⟨j,u,v,w,y⟩ := hit s (by omega) c
    exact ⟨j,u,(List.mem_erase_of_ne (by omega : j ≠ k)).mpr v,w,y⟩

theorem bound (u q h : Nat) (query : Nat → List Nat)
    (cap : ∀ i, (row i).length ≤ u)
    (small : ∀ i, (query i).length ≤ q)
    (hit : ∀ s i, s ≤ i → i < h →
      ∃ k, k ∈ row s ∧ k ∈ query i ∧ s ≤ k ∧ k ≤ i) :
    h + 1 ≤ (u+1)^q := by
  have incl : List.range h ⊆ reachable row q 0 := by
    intro i a
    exact trace row q 0 i (by omega) (query i) (small i)
      (fun s _ l => hit s i l (List.mem_range.mp a))
  have all : Cone.Many h (fun i => i ∈ List.range h) :=
    ⟨Fin.val,fun i => List.mem_range.mpr i.isLt,fun _ _ e => Fin.ext e⟩
  have b := BlockTools.bound (xs := reachable row q 0) all (fun _ m => incl m)
  exact Nat.le_trans (Nat.succ_le_succ b) (budget row u cap q 0)

end ProbeCount
