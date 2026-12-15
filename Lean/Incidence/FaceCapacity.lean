import FaceBuild

namespace FaceCapacity
open FaceBuild FaceBlocks FaceProduct
variable {w p a b n m d k j q : Nat}

/-- Releasing slots in different blocks cannot reduce the number of choices. -/
theorem product (hb : 0 < b) (hn : n ≤ b) :
    rate b (m+n) ≤ (n+1) * rate b m := by
  have := cost (a:=n) (n:=m+n) hb hn
  rwa [Nat.add_sub_cancel] at this

theorem mono (hb : 0 < b) (h : n ≤ m) : rate b n ≤ rate b m := by
  suffices one : ∀ i, rate b i ≤ rate b (i+1) by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (one _)
  intro i
  have t := Nat.mod_add_div i b
  have u := Nat.mod_lt i hb
  conv => lhs; rw [←t,shift hb,base u]
  rw [show i+1=i%b+1+b*(i/b) by omega,shift hb]
  apply Nat.mul_le_mul_left
  by_cases v : i%b+1 < b
  · rw [base v]; omega
  rw [show i%b+1=b by omega]
  simp [rate,Nat.div_self hb]

theorem build (hw : 2 ≤ w) (n : Nat) :
    Build w n (rate (w-1) n) (fun i => rate (w-1) (n-i)) := by
  by_cases lt : n < w-1
  · rw [base lt]
    obtain ⟨V,D,R,l,s⟩ := simplex (show n+1 ≤ w by omega)
    refine ⟨V,D,R,l,s.grd,s.ne,s.rows,s.width,?_⟩
    intro X f
    have := capSize s _ f
    rw [base (show n-Mass.num D X < w-1 by omega)]
    exact BlockTools.weaken (by omega) (s.capacity _ f)
  let r := n-(w-1)
  have z : n=r+(w-1)*1 := by dsimp [r]; omega
  have b := build hw r
  have y := combine (h:=fun i => rate (w-1) (n-i)) (simplex (show w-1+1 ≤ w by omega)) b (by
    intro i j a v
    dsimp
    rw [show n-(i+j)=r-j+(w-1-i) by omega,show w-1+1-i=w-1-i+1 by omega]
    exact product (by omega) (by omega))
  rw [show w-1+r=n by omega,← Nat.pow_one (w-1+1),← shift (by omega),← z] at y
  exact y
termination_by n
decreasing_by omega

/-- Local physical host at any supported budget, including singleton padding. -/
theorem upper (hw : 2 ≤ w) (le : w ≤ p) (hj : j ≤ q) (hk : k ≤ rate (w-1) j) (d : Nat) :
    Realized p w d (d+q) k (rate (w-1) (d+j)) := by
  have t := pad (build hw (d+j)) (by omega) (fun _ _ => mono (by omega) (by omega)) (q-j)
  rw [show d+j+(q-j)=d+q by omega] at t
  exact realize t (by omega) le (by rwa [Nat.add_sub_cancel_left])
end FaceCapacity
