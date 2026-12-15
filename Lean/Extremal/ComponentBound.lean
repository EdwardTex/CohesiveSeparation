import CliqueExtremal
import MoonBound
namespace ComponentBound
open CliqueExtremal MoonBound

-- After removing all other changed factors, a possible K4 or the empty
-- remainder is handled directly. A P4 -> 2K2 factor retains every old MIS.
def Bounded (x : Counts) (m : Nat) :=
  x.a ≤ m ∧ x.b ≤ m ∧ 3*(x.a+x.b) ≤ 5*m + 6*x.c

theorem smallSum {x y : Counts} {u v : Nat}
    (a : x.a ≤ u) (b : x.b ≤ u) (s : 3*(x.a+x.b) ≤ 5*u)
    (i : y.a ≤ v) (j : y.b ≤ v) : Bounded (join x y) (u*v) := by
  have w := Nat.mul_le_mul_right v s
  rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.add_mul] at w
  have := Nat.mul_le_mul_left x.a i
  have := Nat.mul_le_mul_left x.b j
  exact ⟨Nat.mul_le_mul a i,Nat.mul_le_mul b j,by simp only [join]; omega⟩

theorem contained {x y : Counts} {u v : Nat} (a : x.a ≤ u) (b : x.b ≤ x.a)
    (c : x.c = x.b) (k : Bounded y v) : Bounded (join x y) (u*v) := by
  obtain ⟨i,j,w⟩ := k
  refine ⟨Nat.mul_le_mul a i,Nat.mul_le_mul (Nat.le_trans b a) j,?_⟩
  have t := Nat.mul_le_mul_left x.b w
  have m := Nat.mul_le_mul_left (x.a-x.b) i
  have f := Nat.mul_le_mul_right v a
  have p := Nat.mul_le_mul_right v b
  have q := Nat.mul_le_mul_right y.a b
  rw [Nat.mul_left_comm x.b 3] at t
  simp only [Nat.mul_add,Nat.mul_left_comm x.b 5,Nat.mul_left_comm x.b 6] at t
  rw [Nat.sub_mul,Nat.sub_mul] at m
  simp only [join,c]
  omega

theorem cluster {x : Counts} {m : Nat} (a : 9*x.a ≤ 8*m)
    (b : 9*x.b ≤ 7*m) : 3*(x.a+x.b) ≤ 5*m := by omega

def conn (n : Nat) :=
  if n%3=0 then 2*3^(n/3-1)+2^(n/3-1)
  else if n%3=1 then 3^(n/3)+2^(n/3-1)
  else 4*3^(n/3-1)+3*2^(n/3-2)

theorem step (n : Nat) (h : 6 ≤ n) : conn (n+3) ≤ 3*conn n := by
  simp only [conn,show (n+3)%3=n%3 by omega,
    show n/3+1-1=n/3-1+1 by omega,show n/3+1-2=n/3-2+1 by omega,
    show (n+3)/3=n/3+1 by omega,Nat.pow_succ]
  split <;> first | omega | (split; all_goals omega)

theorem large (n : Nat) (h : 20 ≤ n) : 9*conn n ≤ 7*g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    match m with
    | 0 | 1 | 2 => decide
    | k+3 =>
      rw [← Nat.add_assoc,plus _ (by omega)]
      have := ih (20+k) (by omega) (by omega)
      have := step (20+k) (by omega); omega

theorem connected (n : Nat) (h : 8 ≤ n) : 9*conn n ≤ 8*g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    match m with
    | 0 | 1 | 2 => decide
    | k+3 =>
      rw [← Nat.add_assoc,plus _ (by omega)]
      have := ih (8+k) (by omega) (by omega)
      have := step (8+k) (by omega); omega

-- Numerical readout only. The covering of graph shapes is proved in the text.
def observed : List Nat := [4,5,8,9,13,18,27,31,45,53,75,94,125,164,217,288]
theorem table : ∀ i : Fin 13, 9*observed[i.val+3]! ≤ 7*g (i.val+7) := by decide

#print axioms smallSum
#print axioms contained
#print axioms large
#print axioms connected
#print axioms table
end ComponentBound
