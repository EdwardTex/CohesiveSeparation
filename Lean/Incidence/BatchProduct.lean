import Std

namespace BatchProduct
variable {I J K : Type}

def total (L : List I) (f : I → Int) := (L.map f).sum

theorem split (L : List I) (f g : I → Int) :
    total L (fun i => f i + g i) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons i L ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem scale (L : List I) (f : I → Int) (v : Int) :
    total L (fun i => v * f i) = v * total L f := by
  induction L with
  | nil => simp [total]
  | cons i L ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]

theorem swap (S : List I) (T : List J) (f : I → J → Int) :
    total S (fun i => total T (f i)) =
    total T (fun j => total S (fun i => f i j)) := by
  induction S with
  | nil =>
    induction T with
    | nil => rfl
    | cons j T ih => simp [total] at *; exact ih
  | cons i S ih =>
    change total T (f i) + total S (fun a => total T (f a)) =
      total T (fun j => f i j + total S (fun a => f a j))
    rw [split,ih]

-- Pull back one column of the output gradient through a rectangular product.
theorem transpose (S : List I) (T : List J) (A : I → J → Int)
    (g : I → Int) (v : J → Int) :
    total S (fun i => g i * total T (fun j => A i j * v j)) =
    total T (fun j => v j * total S (fun i => A i j * g i)) := by
  simp only [← scale]
  rw [swap]
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

-- The linear term in tr((P+tQ)^2).
theorem trace (S : List I) (P Q : I → I → Int) :
    total S (fun i => total S (fun j => P i j * Q j i + Q i j * P j i)) =
    total S (fun i => total S (fun j => (2 * P j i) * Q i j)) := by
  simp only [split]
  rw [swap S S (fun i j => P i j * Q j i)]
  simp only [Int.mul_assoc, scale _ _ 2]
  simp only [Int.mul_comm]
  omega

end BatchProduct
