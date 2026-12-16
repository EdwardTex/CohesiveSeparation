import FaceReturns
namespace FaceVolume
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceReturns

/-- Product bound for the groups of reverse exchanges. There is no
    logarithm or rounding step in this version of the argument. -/
theorem volume (s : Ledger D Ω C R m a b) (l : num D X+n=m) :
    vol D Ω C R X a ≤ num Ω (rows C X)^(a*num Ω (rows C X)) := by
  induction n generalizing X with
  | zero =>
    have v := unit X (C:=C) (fun W i => by
      have e := FaceBranch.same s.g i.2 (by rw [s.len _ i.1]; omega)
      rw [←e]; exact reflSub _) s
    rw [v]
    by_cases z : num Ω (rows C X)=0
    · simp [z]
    exact Nat.pow_pos (by omega)
  | succ n ih =>
    by_cases p : 0 < num Ω (rows C X)
    case neg =>
      rw [unit X (C:=C) (fun _ i => (p (Mass.one (s.o.all _) i)).elim) s,
        show num Ω (rows C X)=0 by omega,Nat.mul_zero,Nat.pow_zero]
      exact Nat.le_refl _
    have part (x) :
        (if X x then 1 else vol D Ω C R (put X x) a)*block D Ω C R X a 0 x ≤
        block D Ω C R X a 1 x * num Ω (rows C X)^(a*num Ω (tailRows C X x)) := by
      apply Nat.le_trans _ (localStep s x p)
      rw [Nat.mul_comm _ (block _ _ _ _ _ _ _ _)]
      apply Nat.mul_le_mul_left
      by_cases i : X x
      · rw [if_pos i,empty Ω (A:=tailRows C X x) (fun _ j => j.2.2 i),Nat.mul_zero,Nat.pow_zero]
        exact Nat.le_refl _
      have e : tailRows C X x = rows C (put X x) := by
        refine antisym ?_ ?_
        · exact fun _ t => ⟨t.1.1,fun _ h => h.elim (t.1.2 _) (fun e => e.symm ▸ t.2.1)⟩
        exact fun _ t => ⟨⟨t.1,fun _ u => t.2 _ (.inl u)⟩,t.2 _ (.inr rfl),i⟩
      rw [if_neg i,e]
      exact ih (by rw [plus s.g _ i]; omega)
    have all := order D part
    rw [times,telescope s l,times,expon,balance s l,← Nat.mul_assoc,Nat.pow_mul,
        Nat.mul_comm (mul D (block _ _ _ _ _ _ 1))] at all
    exact cancelPow (Nat.le_of_mul_le_mul_right all
      (positive D (fun _ => positive Ω (fun _ => Nat.pow_pos (FaceWeight.pos _ _))))) (by omega)

theorem bound (s : Ledger D Ω C R m a b) (l : num D X+n=m) (ha : 0 < a)
    (p : 0 < num Ω (rows C X)) :
    weight a b ^ n ≤ num Ω (rows C X)^b := by
  have each (x W) : weight a b ^ rank D C R X x W ≤ weight a (rank D C R X x W) ^ b :=
    lower (Nat.le_trans (Mass.mono D (fun _ _ i => i.2.1)) (s.bound W x)) a
  have all := order D (fun x => order Ω (each x))
  simp only [expon,power,s.total] at all
  rw [balance s l] at all
  have h := Nat.le_trans all (Nat.pow_le_pow_left (volume s l) b)
  rw [←Nat.mul_assoc,Nat.mul_comm _ n,Nat.pow_mul,←Nat.pow_mul (num Ω _),Nat.mul_comm _ b,Nat.pow_mul (num Ω _)] at h
  exact cancelPow h (Nat.mul_pos ha p)
end FaceVolume
