import Std

namespace FacetDebt

-- One factor is stored as its excess over one. The list of facets
-- may have overlaps and contains [] for a link with no extensions.
def ways : List Nat → Nat
  | [] => 1
  | x::xs => (x+1) * ways xs

def mass (fs : List (List Nat)) := (fs.map ways).sum

theorem expand (xs : List Nat) : xs.sum + 1 ≤ ways xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.sum_cons, ways]
    have h := Nat.mul_le_mul_left (x+1) ih
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h
    omega

theorem append_sum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem aggregate (fs : List (List Nat)) :
    fs.flatten.sum + fs.length ≤ mass fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    unfold mass at *
    simp only [List.flatten_cons, append_sum, List.length_cons,
      List.map_cons, List.sum_cons]
    have := expand f
    omega

theorem covered {α : Type} (weight : α → Nat) (xs ys : List α)
    (nd : xs.Nodup) (inc : ∀ a, a ∈ xs → a ∈ ys) :
    (xs.map weight).sum ≤ (ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (inc x (by simp))
    rw [List.nodup_cons] at nd
    have h := ih (l ++ r) nd.2 (by
      intro a ha
      have t := inc a (by simp [ha])
      have ne : a ≠ x := by rintro rfl; exact nd.1 ha
      simpa [ne] using t)
    simp only [List.map_append, List.map_cons, append_sum, List.sum_cons] at *
    omega

theorem missing {α : Type} (extra : α → Nat) (live : List α)
    (fs : List (List α)) (nd : live.Nodup)
    (inc : ∀ a, a ∈ live → a ∈ fs.flatten)
    (empty : Nat) (persist : empty + live.length ≤
      (live.map fun a => extra a + 1).sum) :
    empty + fs.length ≤ mass (fs.map (List.map extra)) := by
  have cnt : (live.map fun a => extra a + 1).sum =
      (live.map extra).sum + live.length := by
    clear inc nd persist
    induction live with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have h := covered extra live _ nd inc
  have m := aggregate (fs.map (List.map extra))
  rw [List.length_map, ← List.map_flatten] at m
  omega

end FacetDebt
