import FaceRoute

namespace FaceInteger
open FaceMass FaceMean

/-- The two slot classes have integral sizes. Retain their imbalance
    throughout the product bound instead of rounding to equal halves. -/
def price (k : Nat) :=
  k^k * ((2*(k+k/2))^(k/2) * (2*(k+(k+1)/2))^((k+1)/2))

theorem balance (a b r s h : Nat) (l : a ≤ r) (u : r ≤ s) (e : r+s=a+b)
    (p : 0 < h) :
    (h+r)^r * (h+s)^s ≤ (h+a)^a * (h+b)^b := by
  let f := fun i : Bool => if i then (h+r)*(h+b) else (h+s)*(h+a)
  let g := fun i : Bool => if i then a else b
  let t := (h+a)*(h+b)
  have j : (h+r)*(h+b)*a + (h+s)*(h+a)*b ≤ (h+a)*(h+b)*(a+b) := by
    obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le l
    have w : b=s+d := by omega
    have z := Nat.mul_le_mul_left (h*d) (show a ≤ b by omega)
    have z' : d*h*a ≤ d*h*b := by rw [Nat.mul_comm d h]; exact z
    have c : d*(h+b)*a ≤ d*(h+a)*b := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_right_comm d b a]
      omega
    apply Nat.le_of_add_le_add_right (b:=d*(h+a)*b)
    rw [Nat.add_assoc,←Nat.add_mul _ _ b,←Nat.add_mul,show h+s+d=h+b by omega,
      show h+r=h+a+d by omega,Nat.add_mul,Nat.add_mul,Nat.mul_add _ a b,Nat.mul_comm (h+b)]
    omega
  have z : sum [true,false] (fun i => f i*g i) ≤ t*sum [true,false] g := by
    simpa [sum,t,f,g] using j
  have y := FaceWeight.mean [true,false] g f t
    (Nat.mul_pos (by omega) (by omega)) z
  simp only [sum,g,mul,f,t,if_true,if_false,Bool.false_eq_true,Nat.mul_one,Nat.add_zero] at y
  rw [Nat.pow_add,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at y
  have w : (h+r)^a*(h+s)^b ≤ (h+a)^a*(h+b)^b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (by omega : 0 < h+b) (n:=a))
      (Nat.pow_pos (by omega : 0 < h+a) (n:=b)))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans y (Nat.le_of_eq (by ac_rfl)))
  apply Nat.le_trans _ w
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le l
  have m : b=s+d := by omega
  rw [show (h+r)^r=(h+r)^a*(h+r)^d by rw [←Nat.pow_add,←v],
    show (h+s)^b=(h+s)^s*(h+s)^d by rw [←Nat.pow_add,←m],Nat.mul_right_comm,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem minSplit (a b k : Nat) (l : k=a+b) (p : 0 < k) :
    price k ≤ k^k*((2*(k+a))^a*(2*(k+b))^b) := by
  apply Nat.mul_le_mul_left
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,
    Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (2^a),←Nat.pow_add,←Nat.pow_add,
    show k/2+(k+1)/2=a+b by omega]
  apply Nat.mul_le_mul_left
  rcases Nat.le_total a b with e|e
  · exact balance _ _ _ _ _ (by omega) (by omega) (by omega) p
  rw [Nat.mul_comm ((k+a)^a)]
  exact balance _ _ _ _ _ (by omega) (by omega) (by omega) p

theorem upper (k : Nat) :
    price k ≤ (3*(k+1)*(k+1))^k := by
  have e : 3*(k+1)*(k+1)= (k+1)*(3*(k+1)) := Nat.mul_comm _ _
  rw [price,e,Nat.mul_pow (k+1)]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
  rw [show (3*(k+1))^k=(3*(k+1))^(k/2)*(3*(k+1))^((k+1)/2) by
    rw [←Nat.pow_add,show k/2+(k+1)/2=k by omega]]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

theorem sides (a b n k : Nat) (l : n=a+b) (p : 0 < n) (le : k ≤ n) :
    price k ^ n ≤ (n^n * ((2*(n+a))^a * (2*(n+b))^b))^k := by
  by_cases v : k=n
  · subst k; exact Nat.pow_le_pow_left (minSplit _ _ _ l p) _
  have r : k+1 ≤ n := by omega
  have z := Nat.le_trans (upper k)
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left 3 r) r) k)
  apply Nat.le_trans (Nat.pow_le_pow_left z _)
  rw [←Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_comm _ n,Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (FaceRoute.sides _ _ n l p)
end FaceInteger
