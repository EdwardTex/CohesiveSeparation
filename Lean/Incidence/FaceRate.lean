import FaceProduct

/- Active rows may save one unit per block in a single residue class.
   The physical maximal-face bound only permits that saving at n=b+1. -/
namespace FaceRate
open FaceProduct
variable {b n c q : Nat}

def cheap (b q n : Nat) := b ≤ q ∧ b < n ∧ n%b = 1

def price (b q n : Nat) :=
  if b ≤ q ∧ b < n ∧ n%b = 1 then (b+1)^(n/b-1)*(2*b+1) else rate b n

def bound (b q n : Nat) :=
  if b ≤ q ∧ n=b+1 then 2*b+1 else rate b n

theorem normal (a : ¬cheap b q n) : price b q n = rate b n :=
  if_neg a

theorem before (h : 2 ≤ b) (l : n ≤ b) : price b q n = n+1 := by
  rw [normal (fun t => (Nat.not_lt_of_le l) t.2.1)]
  by_cases k : n < b
  · exact base k
  rw [show n=b by omega]
  simp [rate,Nat.div_self (show 0 < b by omega)]

theorem special (h : 2 ≤ b) (a : cheap b q n) :
    ∃ u, n=1+b*(u+1) ∧ price b q n=(b+1)^u*(2*b+1) := by
  have g := Nat.mod_add_div n b
  rw [a.2.2] at g
  have p : 0 < n/b := Nat.div_pos (Nat.le_of_lt a.2.1) (by omega)
  refine ⟨n/b-1,?_,if_pos a⟩
  rw [Nat.sub_add_cancel p]
  exact g.symm

theorem digit (h : 2 ≤ b) (a : b ≤ q) (u : Nat) :
    price b q (1+b*(u+1))=(b+1)^u*(2*b+1) := by
  have hb : 0 < b := by omega
  have t : b < 1+b*(u+1) := by rw [Nat.mul_succ]; omega
  simp [price,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1 < b),t,a,
    Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (by omega : 1 < b)]

theorem critical (h : 2 ≤ b) :
    price b q (b+1) = if b ≤ q then 2*b+1 else 2*(b+1) := by
  by_cases e : b ≤ q
  · rw [if_pos e,show b+1=1+b*(0+1) by omega,digit h e]
    simp
  rw [if_neg e,normal (fun t => e t.1)]
  have r := shift (b:=b) (by omega) 1 1
  rw [base (by omega : 1 < b),Nat.pow_one,Nat.mul_one,Nat.add_comm 1 b,Nat.mul_comm (b+1)] at r
  exact r

theorem positive (h : 2 ≤ b) : 0 < price b q n := by
  by_cases a : cheap b q n
  · obtain ⟨u,_,e⟩ := special h a
    rw [e]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [normal a]
  exact FaceProduct.positive _ _

theorem ceiling (h : 2 ≤ b) : price b q n ≤ rate b n := by
  by_cases a : cheap b q n
  · obtain ⟨u,e,f⟩ := special h a
    rw [f,e,shift (by omega),base (by omega : 1 < b),Nat.pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_eq (normal a)

theorem liftSmall (h : 2 ≤ b) (a : 0 < c) (z : c < b) :
    rate b (n+c) ≤ (c+1)*price b q n := by
  by_cases l : cheap b q n
  · obtain ⟨u,e,f⟩ := special h l
    rw [f,e,show 1+b*(u+1)+c = (c+1)+b*(u+1) by omega,shift (by omega)]
    have r : rate b (c+1) = c+2 := by
      have k := before (q:=q) h (by omega : c+1 ≤ b)
      rwa [normal (fun t => by have := t.2.1; omega)] at k
    rw [r,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (c+1)]
    apply Nat.mul_le_mul_left
    have t := Nat.mul_le_mul_left b a
    simp only [Nat.mul_one] at t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_succ]
    rw [Nat.mul_left_comm c 2,Nat.mul_comm c b]
    omega
  rw [normal l]
  have y := cost (b:=b) (n:=n+c) (by omega) (Nat.le_of_lt z)
  rwa [Nat.add_sub_cancel] at y

theorem step (h : 2 ≤ b) (a : 0 < c) (z : c ≤ b) :
    price b q (n+c) ≤ (c+1)*price b q n := by
  by_cases j : c < b
  · exact Nat.le_trans (ceiling h) (liftSmall h a j)
  have e : c=b := by omega
  subst c
  by_cases l : cheap b q n
  · obtain ⟨u,t,f⟩ := special h l
    rw [f,t,show 1+b*(u+1)+b = 1+b*(u+1+1) by rw [Nat.mul_succ b (u+1),Nat.add_assoc],
      digit h l.1,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_refl _
  rw [normal l]
  have y := cost (b:=b) (n:=n+b) (by omega) (Nat.le_refl b)
  rw [Nat.add_sub_cancel] at y
  exact Nat.le_trans (ceiling h) y
end FaceRate
