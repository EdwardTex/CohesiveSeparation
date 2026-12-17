import WindowVolume
import TimeTiles

namespace WindowTicks
open Online SilentCore TilePeel
variable {d R i j s t W : Nat} {M : Matrix d} {u v : Vec d}

/- A lane number affects identity, never the time test. -/
theorem tick (h : R > 0) (lane : i < R) : (t*R+i)/R = t := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt lane,Nat.zero_add]

theorem boundedBand (left : i < R) (right : j < R)
    (near : WindowBands.close d s t) :
    WindowBands.close ((d+1)*R-1) (s*R+i) (t*R+j) := by
  have p := Nat.mul_le_mul_right R near.1
  have q := Nat.mul_le_mul_right R near.2
  simp only [WindowBands.close,Nat.add_mul,Nat.one_mul] at *
  omega

theorem common (h : d+1 ≤ i) (f : i+d < W) (near : WindowBands.close d i j) :
    1 ≤ j ∧ j < W := by
  unfold WindowBands.close at *
  omega

theorem cut (h : R > 0) : i/R < t ↔ i < t*R := Nat.div_lt_iff_lt_mul h

def last (R d : Nat) := slots d / R + 1

theorem terminal (h : R > 0) : slots d < t*R ↔ last R d ≤ t :=
  (cut h).symm

theorem silent (h : R > 0) (a : t < last R d ∨ ¬yes M u v) (x : Site d) :
    ¬Live (frame M u v (t*R)) x := by
  apply TimeTiles.noCycle
  exact a.imp_left fun f => Nat.le_of_not_gt fun g => Nat.not_le_of_gt f ((terminal h).mp g)

theorem probe (h : R > 0) :
    Live (frame M u v (last R d * R)) (source d) ↔ yes M u v := by
  constructor
  · exact fun l => Classical.byContradiction fun n => silent h (.inr n) _ l
  intro y
  obtain ⟨S,s,g⟩ := positive (Online.query.mpr y)
  have f : slots d < last R d * R := (terminal h).mpr (Nat.le_refl _)
  rw [frame,if_neg (Nat.not_le_of_gt f)]
  exact ⟨_,s,fun x a => (g x a).1⟩

theorem cost (r : R ≤ d+1) :
    last R d * R ≤ 3*(d+1) := by
  have p := Nat.div_mul_le_self (slots d) R
  simp only [last,Nat.add_mul,Nat.one_mul,slots] at *
  omega

end WindowTicks
