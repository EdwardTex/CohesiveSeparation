import FaceProfileCore
import FaceFacetGrowth

namespace FaceOnset
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceShortage (Band)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X : SetOf V} {b c n m d q k h a t j N s : Nat}

/-- Free of the number of vertices and polynomial in the support-band index. -/
def start (q h : Nat) := h+max q (2*h)

theorem grow (r : Band b q k h) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (p : Node D C X (d+1) q k)
    (lim : limit D (num D X+(d+1+q)) P) (big : start q h ≤ d+1+q)
    (pos : 0 < m) (low : ∀ x, free C X x → m ≤ num Ω (pin C x)) :
    (b+1)*m ≤ num Ω C := by
  by_cases z : FaceScarce.scarce D P (free C X) b
  · have u := FaceShortage.scarce r o cl ok p lim z
    have v : (b+1)*(d+1+q) ≤ num D (free C X) := by unfold start at big; omega
    have w := Nat.le_trans (Nat.mul_le_mul_right m v) (pay Ω p low)
    rw [Nat.mul_right_comm] at w
    exact Nat.le_of_mul_le_mul_right w (by omega)
  exact FaceScarce.branch o ok z p.sup.g pos low

theorem active (r : Band b q k h) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (p : Node D C X d q k)
    (lim : limit D (num D X+(d+q)) P) :
    (b+1)^(d+q-start q h)*k ≤ num Ω C := by
  induction d generalizing C X with
  | zero =>
    rw [show 0+q-start q h=0 by unfold start; omega,Nat.pow_zero,Nat.one_mul]
    exact (many o).mp (rows p)
  | succ d ih =>
    by_cases z : start q h ≤ d+q
    · rw [show d+1+q-start q h=d+q-start q h+1 by omega,Nat.pow_succ',Nat.mul_assoc]
      apply grow r o cl ok p lim (by omega)
        (Nat.mul_pos (Nat.pow_pos (by omega)) (by have := p.sup.hk; omega))
      intro x i
      apply ih (fun _ t => ok _ t.1) (shrink p i)
      rw [plus p.sup.g X i.2,show num D X+1+(d+q)=num D X+(d+1+q) by omega]
      exact lim
    rw [show d+1+q-start q h=0 by omega,Nat.pow_zero,Nat.one_mul]
    exact (many o).mp (rows p)

/-- If the ground set is large, charge every facet, not just the full ones. -/
theorem gain (l : limit D m P) (big : c*m+2*c*j ≤ num D (free C X))
    (low : ∀ x, free C X x → t ≤ num Ω (pin (maximal P) x))
    (pos : 0 < m) (sz : m ≤ 2*(a*j)) :
    (a+1)*(c*t) ≤ a*num Ω (maximal P) := by
  have v := Nat.le_trans (Nat.mul_le_mul_right t big) (FaceFacetGrowth.charge D Ω l low)
  apply Nat.le_of_mul_le_mul_right _ pos
  have r : m*c ≤ a*(2*c*j) := Nat.le_trans (Nat.mul_le_mul_right c sz)
    (Nat.le_of_eq (by ac_rfl))
  rw [Nat.succ_mul,Nat.add_mul]
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left a v) (Nat.le_of_eq (by ac_rfl)))
  rw [Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right t r) (Nat.le_of_eq (by ac_rfl))))

theorem twice (ha : 0 < a) : 2*a^a ≤ (a+1)^a := by
  have v (i : Nat) : (a+i)*a^i ≤ a*(a+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ (a+1),←Nat.mul_assoc a]
      apply Nat.le_trans _ (Nat.mul_le_mul_right (a+1) ih)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]
      exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl))
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right a i))
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [←Nat.mul_assoc,Nat.mul_comm a 2,Nat.two_mul]
  exact v a

theorem rise (f : Nat → Nat) (n : Nat)
    (step : ∀ i, i < n → (a+1)*(c*f i) ≤ a*f (i+1)) :
    (a+1)^n*(c^n*f 0) ≤ a^n*f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v := Nat.mul_le_mul (ih fun i p => step i (by omega)) (Nat.le_refl ((a+1)*c))
    have r := Nat.mul_le_mul_left (a^n) (step n (by omega))
    rw [Nat.pow_succ,Nat.pow_succ c,Nat.pow_succ a]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans v
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))))

/-- N consecutive strict shortfalls against a geometric target are impossible. -/
theorem onset (f g : Nat → Nat) (ha : 0 < a)
    (eq : N=a*j) (start : s ≤ N) (base : c^(N-s)*k ≤ f 0)
    (factor : c^s ≤ 2^j*k) (upper : g N ≤ c^(N+N))
    (rate : ∀ i, g (i+1)=c*g i)
    (step : ∀ i, f (i+1)<g (i+1) → c*f i ≤ f (i+1))
    (jump : ∀ i, i < N → f (i+1)<g (i+1) → (a+1)*(c*f i) ≤ a*f (i+1)) :
    ∀ n, N ≤ n → g n ≤ f n := by
  have back (i) (v : f (i+1)<g (i+1)) : f i < g i := by
    apply Nat.lt_of_not_ge; intro y
    exact Nat.not_lt_of_ge (by rw [rate]; exact Nat.le_trans (Nat.mul_le_mul_left c y) (step i v)) v
  have lower : g N ≤ f N := by
    apply Nat.le_of_not_gt; intro bad
    have desc (i u) (e : i+u=N) : f i < g i := by
      induction u generalizing i with
      | zero => rw [Nat.add_zero] at e; exact e.symm ▸ bad
      | succ u ih => exact back _ (ih _ (by omega))
    have v := rise (a:=a) (c:=c) f N fun i h => jump i h (desc _ (N-(i+1)) (by omega))
    have r := Nat.pow_le_pow_left (twice ha) j
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←eq] at r
    have z := Nat.le_trans (Nat.mul_le_mul r (Nat.mul_le_mul_left (c^N) base)) v
    have h : c^(N+N) ≤ 2^j*(c^N*(c^(N-s)*k)) := by
      have w := Nat.mul_le_mul_left (c^N*c^(N-s)) factor
      rw [←Nat.pow_add,←Nat.pow_add,show N+(N-s)+s=N+N by omega] at w
      rw [Nat.pow_add c N (N-s)] at w
      exact Nat.le_trans w (Nat.le_of_eq (by ac_rfl))
    have t : c^(N+N) ≤ f N := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ha (n:=N))
      exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) z)
    exact Nat.not_lt_of_ge (Nat.le_trans upper t) bad
  intro n l
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  induction u with
  | zero => exact lower
  | succ u ih =>
    rw [←Nat.add_assoc]
    exact Nat.le_of_not_gt fun v => Nat.not_lt_of_ge (ih (by omega)) (back _ v)
end FaceOnset
