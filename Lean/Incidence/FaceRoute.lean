import FaceSlot
namespace FaceRoute
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
variable {u v : Nat}

theorem square (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm j a]; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm j b]; omega

/-- Two possible parities of the insertion slot, with class sizes a and b. -/
theorem sides (a b h : Nat) (l : h=a+b) (p : 0 < h) :
    (3*h)^h ≤ (2*(h+a))^a * (2*(h+b))^b := by
  have small : 2*(a*b) ≤ a*a+b*b := square a b
  let t := 2*((h+a)*(h+b))
  let r := fun i : Bool => if i then a else b
  let f := fun i : Bool => if i then 3*h*(h+b) else 3*h*(h+a)
  have z : 3*((h+b)*a+(h+a)*b) ≤ 2*((h+a)*(h+b)) := by
    rw [l]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm b a]
    omega
  have v := Nat.mul_le_mul_left h z
  have s : sum [true,false] (fun i => f i * r i) ≤ t*sum [true,false] r := by
    simp [sum,f,r,t]
    rw [←Nat.mul_assoc h,Nat.mul_comm h 3,Nat.mul_add (3*h),← Nat.mul_assoc,← Nat.mul_assoc (3*h) (h+a)] at v
    conv => rhs; rw [←l,Nat.mul_comm]
    exact v
  have u := FaceWeight.mean [true,false] r f t
    (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))) s
  simp [sum,f,r,t,mul] at u
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (by omega : 0 < h+b) (n:=a)) (Nat.pow_pos (by omega : 0 < h+a) (n:=b)))
  conv => lhs; lhs; arg 2; rw [l]
  simp only [Nat.pow_add,Nat.mul_pow] at u ⊢
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))

theorem increments (L : List V) (u : Nat) (f : V → Nat) :
    u^L.length*(u+sum L f) ≤ u*mul L (fun x => u+f x) := by
  induction L with
  | nil => simp [mul,sum]
  | cons x L ih =>
    rw [List.length_cons,Nat.pow_succ,sum,mul,Nat.mul_left_comm u (u+f x)]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [Nat.mul_assoc,Nat.mul_left_comm (u+f x)]
    apply Nat.mul_le_mul_left
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm (f x) u]
    omega

theorem token (L : List V) (u h : Nat) (f : V → Nat)
    (enough : 2*h ≤ u+sum L f) :
    (2*h*u)^(L.length+1) ≤ u^2 * mul L (fun y => 2*h*(u+f y)) := by
  have fixed : mul L (fun _ => 2*h) = (2*h)^L.length := by
    clear enough
    induction L with
    | nil => simp [mul]
    | cons x L ih => rw [mul,List.length_cons,Nat.pow_succ',ih]
  have i := Nat.le_trans (Nat.mul_le_mul_left _ enough) (increments L u f)
  have z := Nat.mul_le_mul_left ((2*h)^L.length*u) i
  rw [times,fixed,Nat.pow_succ,Nat.mul_pow,show u^2=u*u by simp [Nat.pow_succ]]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))
end FaceRoute
