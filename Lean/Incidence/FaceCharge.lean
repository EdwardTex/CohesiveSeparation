import FaceRoute
namespace FaceCharge
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceReturns
variable {U F' : SetOf V → V → SetOf V → Nat}

theorem arithmetic (Ω : List (SetOf V)) (A : Family V) (f : SetOf V → Nat) (pt : 0 < m)
    (off : ∀ W, ¬A W → f W=1) (cost : sum Ω (fun W => if A W then f W else 0) ≤ m) :
    mul Ω f * num Ω A ^ num Ω A ≤ m ^ num Ω A := by
  let j := fun W => if A W then 1 else 0
  have e : sum Ω j=num Ω A := FaceMass.indicator Ω A
  have c : sum Ω (fun W => f W * num Ω A * j W) ≤ m * sum Ω j := by
    rw [e]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ cost)
    rw [←FaceMass.scale]
    apply FaceMass.compare
    intro W
    by_cases t : A W <;> simp [j,t]
  have y := FaceWeight.mean Ω j (fun W => f W * num Ω A) m pt c
  have eq (W) : (f W*num Ω A)^j W = f W * (num Ω A)^j W := by
    by_cases t : A W
    · simp [j,t]
    simp [j,t,off W t]
  rw [funext eq,times,expon,e] at y
  exact y

def all (D : List V) (Ω : List (SetOf V)) (f : V → SetOf V → Nat) :=
  mul D (fun x => mul Ω (f x))

structure Charges (D : List V) (Ω : List (SetOf V)) (C : Family V)
    (U F' : SetOf V → V → SetOf V → Nat) (m : Nat) : Prop where
  g : Ground D
  o : Ground Ω
  len : ∀ W, C W → num D W=m
  off : ∀ X x W, ¬tailRows C X x W → U X x W=1 ∧ F' X x W=1
  cost : ∀ X x, sum Ω (fun W => if tailRows C X x W then U X x W else 0) ≤ 2*num Ω (rows C X)
  change : ∀ X x W, F' X x W ^ (m-num D X) ≤
    U X x W ^ 2 * mul D (fun y => if X y then 1 else F' (put X y) x W)

theorem collect (s : Charges D Ω C U F' m) (l : num D X+n=m) :
    all D Ω (F' X)^n ≤ mul D (fun x => (mul Ω (U X x))^2) *
      mul D (fun y => if X y then 1 else all D Ω (F' (put X y))) := by
  let f := fun y x W => if X y then 1 else F' (put X y) x W
  have eq (y) : (if X y then 1 else all D Ω (F' (put X y))) =
      mul D fun x => mul Ω (f y x) := by
    by_cases t : X y <;> simp [f,t,all,ones]
  rw [funext eq,transpose D D (fun y x => mul Ω (f y x)),all,←power,←times]
  apply order
  intro x
  rw [transpose D Ω (fun y W => f y x W),←power,←power,←times]
  apply order
  intro W
  have z := s.change X x W
  rw [show m-num D X=n by omega] at z
  exact z

theorem bound {n : Nat} {X : SetOf V} (s : Charges D Ω C U F' m) (l : num D X+n=m) :
    all D Ω (F' X) ≤ (2^n*num Ω (rows C X))^(2*num Ω (rows C X)) := by
  by_cases t : ∀ x W, ¬tailRows C X x W
  · have e (x W) : F' X x W=1 := (s.off _ _ _ (t x W)).2
    rw [all,show F' X=(fun _ _ => 1) from funext fun x => funext (e x)]
    simp only [ones]
    by_cases z : num Ω (rows C X)=0
    · simp [z]
    exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
  obtain ⟨x,t⟩ := Classical.not_forall.mp t
  obtain ⟨W,t⟩ := Classical.not_forall.mp t
  have i := Classical.byContradiction t
  have p := Mass.one (s.o.all _) i.1
  have mn : 0 < n := by
    have := Mass.strict (s.g.all x) i.2.1 i.2.2 (fun _ _ => i.1.2 _)
    have := s.len W i.1.1
    omega
  have part (x) : (mul Ω (U X x))^2 * (if X x then 1 else all D Ω (F' (put X x))) ≤
      (2^n*num Ω (rows C X))^(2*num Ω (tailRows C X x)) := by
    have v := arithmetic Ω (tailRows C X x) (U X x) (by omega : 0 < 2*num Ω (rows C X))
      (fun _ z => (s.off _ _ _ z).1) (s.cost X x)
    by_cases h : X x
    · have u (W) : U X x W=1 := (s.off _ _ _ (fun z => z.2.2 h)).1
      rw [funext u,ones,Nat.one_pow,if_pos h,Nat.one_mul]
      exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) p)
    have e : tailRows C X x = rows C (put X x) := by
      refine antisym ?_ ?_
      · exact fun _ t => ⟨t.1.1,fun _ u => u.elim (t.1.2 _) (fun e => e.symm ▸ t.2.1)⟩
      exact fun _ t => ⟨⟨t.1,fun _ u => t.2 _ (.inl u)⟩,t.2 _ (.inr rfl),h⟩
    rw [if_neg h]
    have ih := bound (X:=put X x) (n:=n-1) s (by rw [plus s.g _ h]; omega)
    rw [←e] at ih
    apply Nat.le_trans (Nat.mul_le_mul_left _ ih)
    rw [Nat.pow_mul',←Nat.mul_pow,Nat.pow_mul']
    apply Nat.pow_le_pow_left
    rw [Nat.mul_pow,Nat.mul_left_comm]
    have f : 2^n=2^(n-1)*2 := by
      conv => lhs; arg 2; rw [show n=n-1+1 by omega]
      rw [Nat.pow_succ]
    rw [f,Nat.mul_assoc,Nat.mul_pow]
    exact Nat.mul_le_mul_left _ v
  have z := order D part
  rw [times,expon] at z
  have f : FaceMass.fixed D (rows C X) X n :=
    fun _ i => ⟨i.2,by rw [l,s.len _ i.1]⟩
  have v : sum D (fun x => 2*num Ω (tailRows C X x)) = 2*num Ω (rows C X)*n := by
    simp only [Nat.mul_comm 2,FaceMass.scale]
    rw [Nat.mul_right_comm,←FaceMass.balance D Ω f]
    rfl
  rw [v,Nat.pow_mul] at z
  exact cancelPow (Nat.le_trans (collect s l) z) mn
termination_by n
decreasing_by omega
end FaceCharge
