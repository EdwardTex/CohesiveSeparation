import OnlineDAG

/- The time coordinate is not the topological rank. It measures
   distance to the nearer of two exposed sides of the matrix. -/
namespace WindowFold
open Online Online.Site
variable {d : Nat} {M : Matrix d} {u v : Vec d}

def level : Site d → Nat
  | input _ | output _ => 0
  | row i j | col j i => min j.val (d-i.val)

theorem bound (x : Site d) : level x ≤ d := by
  cases x <;> simp only [level] <;> omega

theorem adjacent {x y : Site d} (a : allOn M x y) :
    level x ≤ level y + 1 ∧ level y ≤ level x + 1 := by
  rcases a with a|⟨rfl,rfl⟩
  · cases a <;> simp [level,Fin.last] <;> omega
  simp [level,sink,source]

theorem exposed {p : Nat} {x y : Site d} (s : Switch u v p x y) :
    level x = 0 ∧ level y = 0 := by
  rcases s with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩ <;> simp [level,Fin.last]

/- Six tracks of length d+1 suffice for each level. -/
def slot : Site d → Fin 6 × Idx d
  | input i => (0,i)
  | output j => (1,j)
  | row i j => if j.val ≤ d-i.val then (2,i) else (3,j)
  | col j i => if j.val ≤ d-i.val then (4,i) else (5,j)

theorem inject {x y : Site d} (a : level x = level y) (b : slot x = slot y) :
    x = y := by
  cases x <;> cases y <;> simp only [level,slot] at *
  all_goals try split at b
  all_goals try split at b
  all_goals simp [Fin.ext_iff] at * <;> try omega
  all_goals omega

def block (q : Nat) (x : Site d) := level x / q

theorem compress {q : Nat} (h : 0 < q) {a b : Nat} (le : a ≤ b + 1) :
    a / q ≤ b / q + 1 := by
  have z : b < (b / q + 1) * q := (Nat.div_lt_iff_lt_mul h).mp (by omega)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul h).mpr
  rw [Nat.succ_mul]
  omega

theorem layout {q p : Nat} (h : 0 < q) {x y : Site d} (a : frame M u v p x y) :
    block q x ≤ block q y + 1 ∧ block q y ≤ block q x + 1 :=
  have t := adjacent (inside M u v p _ _ a)
  ⟨compress h t.1,compress h t.2⟩

theorem packed {q : Nat} {x y : Site d} (a : block q x = block q y)
    (b : level x % q = level y % q) (c : slot x = slot y) : x = y := by
  apply inject _ c
  unfold block at a
  rw [← Nat.mod_add_div (level x) q, ← Nat.mod_add_div (level y) q, a,b]

end WindowFold
