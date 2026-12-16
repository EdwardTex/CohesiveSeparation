import FaceMean
namespace FaceWeight
open FaceMean FaceMass FaceSlice
open scoped Classical
variable {V : Type} {D : List V} {a b r i n m h : Nat}

def weight (a r : Nat) := bin (r+a) r

theorem pos (a r : Nat) : 0 < weight a r := FaceSlice.pos (by omega : r ≤ r+a)

theorem ratio (a r : Nat) :
    weight a (r+1)*(r+1) = weight a r*(a+(r+1)) := by
  unfold weight
  rw [show r+1+a=r+a+1 by omega,FaceSlice.ratio,Nat.mul_comm (r+a+1)]
  rw [show r+a+1=a+(r+1) by omega]

theorem last (l : n ≤ i) (a : Nat) : (a+i)^n ≤ weight a n * i^n := by
  induction n with
  | zero => simp [weight,bin]
  | succ n ih =>
    have h : (a+i)*(n+1) ≤ (a+(n+1))*i := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm i]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left a l) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc, Nat.mul_right_comm (weight _ _),ratio]
    have z := Nat.mul_le_mul (ih (by omega)) h
    exact Nat.le_trans z (Nat.le_of_eq (by ac_rfl))

theorem dec (a n : Nat) : weight a (n+1)^n ≤ weight a n^(n+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.succ_pos n) (n:=n))
  rw [←Nat.mul_pow,ratio,Nat.mul_pow,Nat.pow_succ (weight a n),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (last (by omega) _)

theorem lower (l : r ≤ b) (a : Nat) : weight a b ^ r ≤ weight a r ^ b := by
  by_cases z : r=0
  · simp [z,weight,bin]
  induction l with
  | refl => exact Nat.le_refl _
  | @step t h ih =>
    have p : r ≤ t := h
    apply cancelPow _ (by omega : 0 < t)
    rw [←Nat.pow_mul,Nat.mul_comm r,Nat.pow_mul,←Nat.pow_mul (weight a r),
      Nat.mul_comm (t+1),Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left (dec a t) _)
    rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left ih _

theorem common (L : List V) (f : V → Nat) (p : ∀ x, 0 < f x) :
    ∃ H, 0 < H ∧ ∀ x ∈ L, f x ∣ H := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x L ih =>
    obtain ⟨H,q,r⟩ := ih
    refine ⟨H*f x,Nat.mul_pos q (p x),?_⟩
    intro y t
    rcases List.mem_cons.mp t with rfl|t
    · exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (r y t) _

theorem grow (t s r : Nat) (l : s ≤ r) :
    t^r*(t+1)^s ≤ t^s*(t+1)^r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem mean (D : List V) (r u : V → Nat) (t : Nat) (pt : 0 < t)
    (h : sum D (fun x => u x * r x) ≤ t * sum D r) :
    mul D (fun x => u x ^ r x) ≤ t ^ sum D r := by
  have l := order D (fun x => Nat.pow_le_pow_left (tangent t (u x)) (r x))
  simp only [Nat.mul_pow,←Nat.pow_mul,times,expon] at l
  have e : sum D (fun x => t*r x) = t * sum D r := by
    simp only [Nat.mul_comm t,scale]
  rw [e,Nat.mul_assoc,Nat.mul_assoc (t^sum D r)] at l
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans l (Nat.mul_le_mul_left _ (grow _ _ _ h)))
    (Nat.mul_pos (Nat.pow_pos pt) (Nat.pow_pos (Nat.succ_pos _)))

theorem localMean (g : FaceCount.Ground D) (r : V → Nat) (P : V → Prop)
    (h : ∀ x, ¬P x → r x=0) (pm : 0 < m)
    (cover : Mass.num D P+n ≤ m) (total : sum D r=a*n) :
    mul D (fun x => weight a (r x)^r x) * n^(a*n) ≤
      mul D (fun x => weight a (r x-1)^r x) * m^(a*n) := by
  let f := fun x => weight a (r x-1)
  obtain ⟨H,p,w⟩ := common D f (fun _ => pos _ _)
  let u := fun x => weight a (r x)*n*(H/f x)
  have eq (x) : f x*u x = weight a (r x)*n*H := by
    dsimp [u]
    rw [Nat.mul_left_comm,Nat.mul_div_cancel' (w _ (g.all _))]
  have part (x) : u x * r x ≤ ((if P x then a else 0)+r x)*n*H := by
    cases e : r x with
    | zero => simp
    | succ j =>
      have l : P x := Classical.byContradiction fun b => by have := h x b; omega
      rw [if_pos l]
      apply Nat.le_of_mul_le_mul_left _ (pos a (r x-1))
      change f x * _ ≤ f x * _
      rw [←Nat.mul_assoc,eq,e,Nat.mul_right_comm _ H,Nat.mul_right_comm _ n,ratio]
      simp only [f,e,Nat.add_sub_cancel,Nat.mul_assoc]
      exact Nat.le_refl _
  have bound : sum D (fun x => u x * r x) ≤ m*H*sum D r := by
    apply Nat.le_trans (compare (D:=D) part)
    have ind : sum D (fun x => if P x then a else 0)= Mass.num D P*a := by
      rw [←indicator,←scale]; congr 1; funext x; by_cases k : P x <;> simp [k]
    rw [scale,scale,sumAdd,ind,total,Nat.mul_comm (Mass.num D P),←Nat.mul_add]
    have := Nat.mul_le_mul_right H (Nat.mul_le_mul_right n (Nat.mul_le_mul_left a cover))
    exact Nat.le_trans this (Nat.le_of_eq (by ac_rfl))
  have z := Nat.mul_le_mul_left (mul D (fun x => f x^r x)) (mean D r u (m*H) (Nat.mul_pos pm p) bound)
  rw [← times] at z
  simp only [←Nat.mul_pow,eq] at z
  simp only [Nat.mul_pow,times,expon,total] at z
  rw [← Nat.mul_assoc _ (m^_) (H^_)] at z
  exact Nat.le_of_mul_le_mul_right z (Nat.pow_pos p)
end FaceWeight
