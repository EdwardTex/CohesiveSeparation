import Std

namespace ForkBound

variable {X V : Type} (uses : V → X → Bool)

theorem charge (D : List V) (L : List X)
    (hit : ∀ x ∈ L, ∃ v ∈ D, uses v x = true) (b : Nat)
    (cap : ∀ v ∈ D, (L.filter (uses v)).length ≤ b) :
    L.length ≤ D.length * b := by
  induction D generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons x xs => simpa using hit x (by simp)
  | cons v D ih =>
    let rest := L.filter (fun x => !(uses v x))
    have t : ∀ x ∈ rest, ∃ w ∈ D, uses w x = true := by
      intro x h
      obtain ⟨a,g⟩ := List.mem_filter.mp h
      obtain ⟨w,m,s⟩ := hit x a
      rcases List.mem_cons.mp m with rfl|d
      · simp [s] at g
      exact ⟨w,d,s⟩
    have small : ∀ w ∈ D, (rest.filter (uses w)).length ≤ b := by
      intro w d
      have incl : rest.Sublist L := List.filter_sublist
      exact Nat.le_trans (incl.filter (uses w)).length_le (cap w (by simp [d]))
    have r := ih rest t small
    have size : (L.filter (uses v)).length + rest.length = L.length := by
      unfold rest
      clear cap r t small hit
      induction L with
      | nil => simp
      | cons x xs h => cases e : uses v x <;> simp [List.filter,e] <;> omega
    have a := cap v (by simp)
    rw [List.length_cons,Nat.succ_mul]
    omega

def bound (b d : Nat) : Nat → Nat
  | 0 => d
  | n+1 => 1+b*bound b d n

-- Each node fixes another vertex. Leaves are lists at fixed ridges.
def tree (b d : Nat) : Nat → List X → Prop
  | 0, L => L.length ≤ d
  | k+1, L => L = [] ∨ ∃ x xs, L = x::xs ∧ ∃ D : List V, D.length ≤ b ∧
      (∀ f ∈ xs, ∃ v ∈ D, uses v f = true) ∧
      ∀ v ∈ D, tree b d k (xs.filter (uses v))

theorem pack {b d k : Nat} {L : List X} (h : tree uses b d k L) :
    L.length ≤ bound b d k := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [bound]
    rcases h with rfl|⟨x,xs,rfl,D,c,h,t⟩
    · simp
    have a := charge uses D xs h (bound b d k) (fun v i => ih (t v i))
    have z := Nat.le_trans a (Nat.mul_le_mul_right _ c)
    simp only [List.length_cons]
    omega

end ForkBound
