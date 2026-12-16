import FaceOrder
import FaceInteger
namespace FaceRidge
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceSwaps FaceReturns
open FaceAnchor (tour)
variable {G : V → V → Prop} {A B : SetOf V} {z : V}
open FaceOrder FaceDouble
open FaceBlocks (nil)

def incident (C : Family V) (A W : SetOf V) := C W ∧ ∃ x, W x ∧ drop W x=A

noncomputable def term (C : Family V) (f : SetOf V → SetOf V → Nat) (A W : SetOf V) :=
  if incident C A W then f A W else 1

theorem delta {U : Type} {L : List U} (g : Ground L) (x : U) (a : Nat) :
    mul L (fun y => if x=y then a else 1) = a := by
  have one : num L (fun y => x=y)=1 :=
    Nat.le_antisymm (Mass.solo (x:=x) g.nd (fun _ _ t => t.symm))
      (Mass.one (g.all x) rfl)
  rw [pick L (fun y => x=y),one,Nat.pow_one]

theorem regroup (g : Ground D) (o : Ground Ω) (C : Family V) (f : SetOf V → SetOf V → Nat) :
    mul Ω (fun A => mul Ω (term C f A)) =
      mul D (fun x => mul Ω (fun W => if C W ∧ W x then f (drop W x) W else 1)) := by
  let v := fun A x W => if C W ∧ W x ∧ drop W x=A then f A W else 1
  have a (A W) : term C f A W = mul D fun x => v A x W := by
    by_cases i : incident C A W
    · rw [term,if_pos i]
      obtain ⟨j,x,u,rfl⟩ := i
      rw [←delta g x (f _ _)]
      congr 1; funext y
      by_cases b : x=y
      · subst y; simp [v,u,j]
      have t : drop W y ≠ drop W x := fun e => by
        have l : drop W y x := ⟨u,b⟩
        rw [e] at l; exact l.2 rfl
      simp [v,t,b]
    have e (x) : v A x W=1 := if_neg (fun t => i ⟨t.1,x,t.2⟩)
    rw [term,if_neg i,funext e,ones]
  have b (x W) : (mul Ω fun A => v A x W) = if C W ∧ W x then f (drop W x) W else 1 := by
    by_cases t : C W ∧ W x
    · rw [if_pos t,← delta o (drop W x) (f _ _)]
      congr 1; funext A
      by_cases i : drop W x=A
      · rw [←i]; simp [v,t.1,t.2]
      simp [v,i]
    have e (A) : v A x W=1 := if_neg (fun i => t ⟨i.1,i.2.1⟩)
    rw [if_neg t,funext e,ones]
  rw [transpose Ω Ω (term C f),transpose D Ω (fun x W => if C W ∧ W x then f (drop W x) W else 1)]
  congr 1; funext W
  rw [funext (fun A => a A W),transpose Ω D (fun A x => v A x W),funext (fun x => b x W)]

theorem incidences (s : Site D Ω C G m k) (i : incident C A W) :
    incident C A=rows C A := by
  obtain ⟨p,x,t,rfl⟩ := i
  refine antisym ?_ ?_
  · rintro T ⟨j,y,u,e⟩
    rw [←e]; exact ⟨j,fun _ f => f.1⟩
  rintro T ⟨j,v⟩
  have z := FaceRows.minus s.g t
  obtain ⟨y,u,n⟩ := gap (D:=D) (A:=drop W x) (B:=T) (by rw [s.len T j]; rw [s.len W p] at z; omega)
  exact ⟨j,y,u,(FaceBranch.same (W:=drop T y) s.g
    (fun _ h => ⟨v _ h,fun e => n (e ▸ h)⟩ : sub (drop W x) (drop T y))
    (by have := FaceRows.minus s.g u; rw [s.len T j] at this; rw [s.len W p] at z; omega)).symm⟩

noncomputable def baseCost (D : List V) (Ω : List (SetOf V)) (G : V → V → Prop) (C : Family V)
    (A W : SetOf V) :=
  num Ω (rows C A) * (2*(num Ω (rows C A)+num Ω (group D G C A W)))

def minimum (k u t : Nat) :=
  ∀ a b n, n=a+b → 0 < n → k ≤ n →
    u ^ n ≤ (n^n * ((2*(n+a))^a * (2*(n+b))^b))^t

theorem byClass (s : Site D Ω C G m k) {u t : Nat} (low : minimum k u t) (A : SetOf V) :
    mul Ω (term C (fun _ _ => u) A) ≤ (mul Ω (term C (baseCost D Ω G C) A))^t := by
  by_cases t : ∃ W, incident C A W
  case neg =>
    have e (W) : ¬incident C A W := fun i => t ⟨W,i⟩
    rw [←power]; apply order; intro W; simp [term,e]
  obtain ⟨W,t⟩ := t
  have eq := incidences s t
  let f : Family V := fun T => rows C A T ∧ side D G A T
  let z := rest (rows C A) f
  let n := num Ω (rows C A)
  have l : n=num Ω f+num Ω z := splitSize Ω (fun _ i => i.1)
  have pos : 0 < n := Mass.one (s.o.all W) (eq ▸ t)
  have le : k ≤ n := by
    obtain ⟨p,x,j,e⟩ := t
    dsimp [n]; rw [←e]; exact s.sup W p x j
  have val (T) : term C (baseCost D Ω G C) A T =
      (if rows C A T then n else 1) *
      ((if f T then 2*(n+num Ω f) else 1) * (if z T then 2*(n+num Ω z) else 1)) := by
    by_cases i : rows C A T
    · by_cases j : side D G A T
      · have g : group D G C A T=f := by funext U; simp [group,f,j]
        simp [term,eq,i,baseCost,g,z,rest,f,j,n]
      have g : group D G C A T=z := by
        funext U; by_cases v : rows C A U <;> simp [group,z,rest,f,j,v]
      simp [term,eq,i,baseCost,g,z,rest,f,j,n]
    simp [term,eq,i,f,z,rest]
  have val' : term C (fun _ _ => u) A=(fun T => if rows C A T then u else 1) := by
    funext T; simp [term,eq]
  have pp (c : Nat) : (mul Ω fun T => if f T then c else 1) = c ^ num Ω f := by
    rw [←pick]; congr 1; funext T; by_cases r : f T <;> simp only [r,if_true,if_false]
  rw [val',pick,funext val,times,times,pick,pp,pick]
  exact low _ _ n l pos le

theorem basic (k : Nat) : minimum k (3*k*k) 1 := by
  intro a b n l pos le
  rw [Nat.pow_one]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left 3 le) le) _)
  rw [Nat.mul_comm _ n,Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (FaceRoute.sides _ _ n l pos)


theorem perRidge (s : Site D Ω C G m k) (A : SetOf V) :
    mul Ω (term C (fun _ _ => 3*k*k) A) ≤ mul Ω (term C (baseCost D Ω G C) A) := by
  simpa only [Nat.pow_one] using byClass s (basic k) A

theorem integer (k : Nat) : minimum k (FaceInteger.price k) k :=
  fun a b n => FaceInteger.sides a b n k
end FaceRidge
