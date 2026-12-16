import Std

namespace ForestLift

-- In the intended finite model A, B and C have size n. Fill each of
-- the three left sides with its own pads up to 3n. Each right side has 3n.
inductive Side where | b | c | x
inductive Node (V P Q R : Type) where
  | raw (v : V) | b (v : V) | c (v : V) | apex
  | padB (i : P) | padC (i : P) | padX (i : Q) | right (s : Side) (i : R)

variable {V P Q R : Type}
open Node

def left : Side → (Node V P Q R) → Prop
  | .b, .b _ | .b, .padB _ | .c, .c _ | .c, .padC _
  | .x, .apex | .x, .padX _ => True
  | _, _ => False

def edge (G : V → V → Prop) : (Node V P Q R) → (Node V P Q R) → Prop
  | .raw u, .raw v => G u v
  | .raw _, .b _ | .b _, .raw _ | .raw _, .c _ | .c _, .raw _
  | .raw _, .apex | .apex, .raw _ | .b _, .c _ | .c _, .b _ => True
  | .right s _, v | v, .right s _ => left s v
  | _, _ => False

variable {G : V → V → Prop} {i j : V} {w : (Node V P Q R)}

theorem spoke : edge G (raw i) w ∧ edge G apex w ↔ ∃ v, w = raw v ∧ G i v := by
  cases w <;> simp [edge,left]

theorem cross : edge G (b i) w ∧ edge G (c j) w ↔ ∃ v, w = raw v := by
  cases w <;> simp [edge,left]
  rename_i s _
  cases s <;> simp [left]

theorem auxiliary {s : Side} {u : (Node V P Q R)} {r : R} (m : left s u) :
    ¬ (edge G u w ∧ edge G (right s r) w) := by
  cases s <;> cases u <;> simp [left] at m <;> cases w <;> simp [edge,left]

def internal (G : V → V → Prop) : (Node V P Q R) → (Node V P Q R) → Prop
  | .b _, .c _ | .c _, .b _ => False
  | u, v => edge G u v

theorem remainingB : internal G (raw i) w ∧ internal G (b j) w →
    ∃ v, w = raw v ∧ G i v := by
  cases w <;> simp [internal,edge,left]

theorem remainingC : internal G (raw i) w ∧ internal G (c j) w →
    ∃ v, w = raw v ∧ G i v := by
  cases w <;> simp [internal,edge,left]

-- Exact projection once the raw-neighbor counts are known. No hypothesis
-- on how many synchronous rounds the original input takes.
theorem rounds (degree : (V → Prop) → V → Nat) (n k : Nat)
    (A D T : Nat → V → Prop) (hd : D 0 = A 0) (ht : T 0 = A 0)
    (rawStep : ∀ r v, A (r+1) v ↔ A r v ∧ k ≤ degree (A r) v)
    (degreeStep : ∀ r v, D (r+1) v ↔ D r v ∧ 2*n+1+k ≤ 2*n+1+degree (D r) v)
    (supportStep : ∀ r v, T (r+1) v ↔ T r v ∧ k ≤ degree (T r) v)
    (r : Nat) : D r = A r ∧ T r = A r := by
  induction r with
  | zero => exact ⟨hd,ht⟩
  | succ r ih =>
    constructor
    · funext v
      apply propext
      rw [degreeStep,rawStep,ih.1,Nat.add_le_add_iff_left]
    · funext v
      exact propext (by rw [supportStep,rawStep,ih.2])

end ForestLift
