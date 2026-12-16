import FaceWeight
namespace FaceReturns
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}

def rows (C : Family V) (X : SetOf V) := fun W => C W ∧ sub X W

def tailRows (C : Family V) (X : SetOf V) (y : V) :=
  fun W => rows C X W ∧ W y ∧ ¬X y

def back (C : Family V) (R : SetOf V → V → SetOf V) (X : SetOf V) (x : V) (W : SetOf V) :=
  fun y => rows C X W ∧ R W x y ∧ ¬X y

noncomputable def rank (D : List V) (C : Family V) (R : SetOf V → V → SetOf V)
    (X : SetOf V) (x : V) (W : SetOf V) := num D (back C R X x W)

structure Ledger (D : List V) (Ω : List (SetOf V)) (C : Family V)
    (R : SetOf V → V → SetOf V) (m a b : Nat) : Prop where
  g : Ground D
  o : Ground Ω
  len : ∀ W, C W → num D W=m
  src : ∀ W x y, R W x y → W y ∧ ¬W x
  bound : ∀ W x, num D (R W x) ≤ b
  total : ∀ X x, sum Ω (rank D C R X x) = a*num Ω (tailRows C X x)

noncomputable def vol (D : List V) (Ω : List (SetOf V)) (C : Family V)
    (R : SetOf V → V → SetOf V) (X : SetOf V) (a : Nat) :=
  mul D (fun x => mul Ω (fun W => weight a (rank D C R X x W)))

noncomputable def block (D : List V) (Ω : List (SetOf V)) (C : Family V)
    (R : SetOf V → V → SetOf V) (X : SetOf V) (a i : Nat) (x : V) :=
  mul Ω (fun W => weight a (rank D C R X x W-i) ^ rank D C R X x W)

theorem empty {A : SetOf V} (D : List V) (e : ∀ x, ¬A x) : num D A=0 := by
  rw [show A=FaceBlocks.nil V from antisym (fun _ p => (e _ p).elim) (fun _ t => t.elim),
    FaceBlocks.zero]

theorem down (s : Ledger D Ω C R m a b) (size : num D X+n=m) (i : rows C X W) :
    num D (rest W X)=n := by
  have := s.len W i.1
  have := splitSize D i.2
  omega

theorem step (s : Ledger D Ω C R m a b) (X : SetOf V) (x y : V) (W : SetOf V) :
    (if X y then 1 else weight a (rank D C R (put X y) x W)) =
    if back C R X x W y then weight a (rank D C R X x W-1)
    else if rows C X W ∧ rest W X y then weight a (rank D C R X x W) else 1 := by
  by_cases t : X y
  · simp [t,back,rest]
  rw [if_neg t]
  by_cases u : rows C X W ∧ rest W X y
  · have p : rows C (put X y) W :=
      ⟨u.1.1,fun _ f => f.elim (u.1.2 _) (fun e => e.symm ▸ u.2.1)⟩
    have e : back C R (put X y) x W=drop (back C R X x W) y := by
      funext z; simp [back,drop,put,p,u.1,and_assoc]
    rw [if_pos u]
    by_cases h : back C R X x W y
    · have k := FaceRows.minus s.g h
      rw [if_pos h,rank,e,rank,show num D (drop (back C R X x W) y)=
        num D (back C R X x W)-1 by omega]
    have j : drop (back C R X x W) y = back C R X x W :=
      antisym (fun _ f => f.1) (fun _ f => ⟨f,fun e => h (e ▸ f)⟩)
    rw [if_neg h,rank,e,j]; rfl
  have l : ¬back C R X x W y := fun p => u ⟨p.1,(s.src _ _ _ p.2.1).1,t⟩
  have z : rank D C R (put X y) x W=0 :=
    empty D fun _ p => u ⟨⟨p.1.1,fun _ f => p.1.2 _ (.inl f)⟩,p.1.2 _ (.inr rfl),t⟩
  rw [if_neg l,if_neg u,z]
  simp [weight,FaceSlice.bin]

theorem single (s : Ledger D Ω C R m a b) (size : num D X+n=m) (x : V) (W : SetOf V) :
    (mul D (fun y => if X y then 1 else weight a (rank D C R (put X y) x W))) *
      weight a (rank D C R X x W)^rank D C R X x W =
    weight a (rank D C R X x W)^n * weight a (rank D C R X x W-1)^rank D C R X x W := by
  let A := back C R X x W
  let B := fun y => rows C X W ∧ rest W X y
  let r := rank D C R X x W
  have sub' : sub A B := fun _ i => ⟨i.1,(s.src _ _ _ i.2.1).1,i.2.2⟩
  have val (y) : (if X y then 1 else weight a (rank D C R (put X y) x W)) =
      (if A y then weight a (r-1) else 1)*(if rest B A y then weight a r else 1) := by
    rw [step s]
    by_cases t : A y
    · rw [if_pos (show back C R X x W y from t),if_pos t,if_neg (show ¬rest B A y from fun i => i.2 t),Nat.mul_one]
    change (if A y then _ else if B y then _ else _) = _
    simp [rest,t,r]
  rw [funext val,times,pick,pick]
  have z : weight a r^num D B=weight a r^n := by
    by_cases i : rows C X W
    · rw [show B=rest W X from antisym (fun _ p => p.2) (fun _ p => ⟨i,p⟩),down s size i]
    have f : r=0 := empty D fun _ p => i p.1
    rw [f]; simp [weight,FaceSlice.bin]
  change _ * weight a r^num D A = weight a r^n * _
  rw [←z,splitSize D sub',Nat.pow_add]
  change _ = _ * weight a (r-1)^num D A
  ac_rfl

theorem telescope (s : Ledger D Ω C R m a b) (size : num D X+n=m) :
    mul D (fun y => if X y then 1 else vol D Ω C R (put X y) a) *
      mul D (block D Ω C R X a 0) = vol D Ω C R X a ^ n * mul D (block D Ω C R X a 1) := by
  let f := fun y x W => if X y then 1 else weight a (rank D C R (put X y) x W)
  have t (y) : (if X y then 1 else vol D Ω C R (put X y) a) =
      mul D fun x => mul Ω (f y x) := by
    by_cases p : X y <;> simp [p,f,ones,vol]
  rw [funext t,transpose D D (fun y x => mul Ω (f y x)),vol,←power,←times,←times]
  congr 1; funext x
  rw [transpose D Ω (fun y W => f y x W),block,block,←power,←times,←times]
  congr 1; funext W
  simp only [Nat.sub_zero]
  exact single s size x W

theorem localStep (s : Ledger D Ω C R m a b) (x : V) (p : 0 < num Ω (rows C X)) :
    block D Ω C R X a 0 x * num Ω (tailRows C X x)^(a*num Ω (tailRows C X x)) ≤
    block D Ω C R X a 1 x * num Ω (rows C X)^(a*num Ω (tailRows C X x)) := by
  simp only [block,Nat.sub_zero]
  apply localMean s.o _ (fun W => rows C X W ∧ ¬W x) _ p _ (s.total X x)
  · intro W t
    exact empty D fun _ u => t ⟨u.1,(s.src _ _ _ u.2.1).2⟩
  exact Mass.disj Ω (fun _ _ i j => i.2 j.2.1) (fun _ _ i => i.1) (fun _ _ i => i.1)

theorem unit (X : SetOf V)
    (h : ∀ W, rows C X W → ∀ y, W y → X y) (s : Ledger D Ω C R m a b) :
    vol D Ω C R X a = 1 := by
  have z (x W) : rank D C R X x W = 0 :=
    empty D fun _ t => t.2.2 (h _ t.1 _ (s.src _ _ _ t.2.1).1)
  simp [vol,z,weight,FaceSlice.bin,ones]

theorem balance (s : Ledger D Ω C R m a b) (l : num D X+n=m) :
    sum D (fun x => a*num Ω (tailRows C X x))=a*(num Ω (rows C X)*n) := by
  have f : FaceMass.fixed D (rows C X) X n :=
    fun _ i => ⟨i.2,by rw [l,s.len _ i.1]⟩
  simp only [Nat.mul_comm a,FaceMass.scale]
  rw [← FaceMass.balance D Ω f]
  rfl
end FaceReturns
