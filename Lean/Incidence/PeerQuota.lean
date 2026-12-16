import PeerSupport

namespace PeerQuota
open RecipeCap PeerSupport

variable {A : Type} {K L : List A} {p q T : Nat} {v : Bag A}

def need (K : List A) (p : Nat) (v : Bag A) :=
  ∀ a, a ∈ K → p ≤ v a

def size [DecidableEq A] (K : List A) (p : Nat) :=
  fun a => if a ∈ K then p else 0

theorem volume (ok : need K p v) : K.length * p ≤ mass K v := by
  induction K with
  | nil => simp [mass]
  | cons i l ih =>
    have h := ih (fun j hj => ok j (List.mem_cons_of_mem i hj))
    have k := ok i (by simp)
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem normalize (budget : T ≤ K.length * p)
    (small : q ≤ T) (inside : mass K v ≤ mass L v) :
    (need K p v ∧ q ≤ mass L v ∧ q ≤ mass L v ∧ T ≤ mass L v) ↔ need K p v := by
  refine ⟨And.left,fun h => ?_⟩
  have u := volume h
  exact ⟨h,by omega,by omega,by omega⟩

theorem two (x y : Nat) (lo : p ≤ q) (hi : T ≤ 2*q) (t : x+y ≤ mass L v) :
    (p ≤ x ∧ q ≤ x ∧ q ≤ y ∧ T ≤ mass L v) ↔ q ≤ x ∧ q ≤ y := by omega

theorem least [DecidableEq A] : minimal (need K p) (size K p) := by
  refine ⟨fun i h => by simp [size,h],?_⟩
  intro w ok _ i
  by_cases h : i ∈ K
  · simpa [size,h] using ok i h
  simp [size,h]

theorem exactCap (nonempty : ∃ i, i ∈ K) : bounded (need K p) q ↔ p ≤ q := by
  classical
  constructor
  · intro b
    obtain ⟨i,h⟩ := nonempty
    simpa [size,h] using b (size K p) least i
  intro le w m a
  have mini : minimal (need K p) (size K p) := least
  have down : sub (size K p) w := by
    intro i
    by_cases h : i ∈ K
    · simpa [size,h] using m.1 i h
    simp [size,h]
  have := m.2 _ mini.1 down a
  unfold size at this
  split at this <;> omega

theorem packingGap {b : Nat} (massBound : T ≤ b*(b+1)/2*p) (cap : q ≤ T-1)
    (pos : 0 < T) : q+1 ≤ b*(b+1)/2*p := by omega

end PeerQuota
