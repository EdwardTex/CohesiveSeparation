import WindowFold
import SlideClock

/- A carrier at H and a carrier at H-16B can communicate.
   All offsets are in physical ticks, independent of the lane count. -/
namespace WindowBands
open WindowFold Online
variable {B W R i j t l a b : Nat}

def center (W B l : Nat) := W - (100 + 16*l)*B
def close (d a b : Nat) := a ≤ b+d ∧ b ≤ a+d
def band (B h c t : Nat) := h+c*B ≤ t ∧ t < h+(c+1)*B

theorem neighbors (p : i ≤ j+1) (q : j ≤ i+1) :
    close (16*B) (center W B i) (center W B j) := by
  have h := Nat.mul_le_mul_right B p
  have g := Nat.mul_le_mul_right B q
  simp only [center,close,Nat.add_mul,Nat.mul_assoc,Nat.succ_mul] at *
  omega

theorem room (h : (600 + 16*l)*B ≤ W) (p : i ≤ l) :
    500*B ≤ center W B i ∧ center W B i + 100*B ≤ W := by
  have u := Nat.mul_le_mul_right B p
  simp only [center,Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem transfer {d q p : Nat} {M : Matrix d} {u v : Vec d} {x y : Site d}
    (pos : 0 < q) (arc : frame M u v p x y)
    (s : band B (center W B (block q x)) 2 a)
    (r : band B (center W B (block q y)) 2 b) :
    close (17*B) a b := by
  obtain ⟨f,g⟩ := layout pos arc
  have z := neighbors (W:=W) (B:=B) f g
  unfold close band at *
  omega

theorem separate {c e : Nat}
    (u : (100+16*i)*B ≤ W) (v : (100+16*j)*B ≤ W)
    (p : band B (center W B i) c t) (q : band B (center W B j) e t) :
    c+16*j = e+16*i := by
  unfold band center at *
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *
  apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro h
  all_goals
    have f := Nat.mul_le_mul_right B h
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.succ_mul] at f
    omega

theorem port {h g s : Nat} (u : close (16*B) h g)
    (p : band B h 21 a) (q : band B g 21 b)
    (lo : s+60*B ≥ h ∧ s+59*B < h) (hi : band B h 99 t) :
    close (100*B) a s ∧ close (100*B) a t ∧ ¬close (100*B) s t ∧
    close (100*B) a b := by
  unfold band close at *
  omega

theorem reserve {x y z : Nat} (h : i+2 ≤ B)
    (a : x = t + 4*B + i+1) (b : y+100*B+1 = x)
    (c : z+50*B = x) :
    ¬close (100*B) x y ∧ close (100*B+1) x y ∧
    close (96*B) x z ∧ close (96*B) z y := by
  unfold close
  omega

theorem spans {s u : Nat} (h : 600*B ≤ W) (p : i+j < B)
    (o : 98*B ≤ s ∧ s < 99*B) (n : band B (center W B 0) 1 u) :
    SlideClock.span i (100*B+i-j) s = 100*B-j ∧
    SlideClock.span (W+i) (center W B 0+i+j) u = 100*B-j := by
  simp only [SlideClock.span,band,center] at *
  omega

theorem guard {s : Nat} (h : 600*B ≤ W) (p : i+1 < B)
    (c : center W B 0 ≤ s ∧ s < center W B 0+3*B) :
    SlideClock.span s (center W B 0-96*B+i) (center W B 0+4*B+i+1) =
      100*B+1 := by
  simp only [SlideClock.span,center] at *
  omega

end WindowBands
