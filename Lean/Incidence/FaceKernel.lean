import FaceBranch
import NetRoute

/- Local counting lemmas for a cross-section of an active relation. -/
namespace FaceKernel
open Cone BlockTools
variable {I R T : Type} {z k w b m j q u : Nat}

theorem protect (bans : List T) (pin : T → List I) (agrees : R → I → Prop)
    (proj : R → T) (alive : R → Prop)
    (small : ∀ y ∈ bans, (pin y).length ≤ b)
    (block : ∀ y ∈ bans, ∀ x, alive x → (∀ i ∈ pin y, agrees x i) → proj x ≠ y) :
    ∃ Z : List I, Z.length ≤ bans.length*b ∧
      ∀ x, alive x → (∀ i ∈ Z, agrees x i) → proj x ∉ bans := by
  refine ⟨_,NetRoute.flat small,fun x a e h => block _ h x a (fun i t => ?_) rfl⟩
  exact e i (List.mem_flatMap.mpr ⟨_,h,t⟩)

theorem project (A : R → Prop) (Q : T → Prop) (f : R → T) (code : R → Fin w)
    (inj : ∀ x y, A x → A y → f x = f y → code x = code y → x = y)
    (maps : ∀ x, A x → Q (f x)) (size : Many k A) (gap : z*w < k) :
    Many (z+1) Q := by
  apply Classical.byContradiction
  intro no
  obtain ⟨L,h,c⟩ := FaceBranch.shortlist no
  have a : Many k (fun p : T × Fin w => Q p.1) := by
    apply mapMany (fun x y => A x ∧ y = (f x,code x)) _ _ size
    · exact fun x t => ⟨_,maps x t,t,rfl⟩
    rintro x y _ ⟨t,rfl⟩ ⟨v,e⟩
    exact inj x y t v (congrArg Prod.fst e) (congrArg Prod.snd e)
  let g := fun y : T => (List.finRange w).map (fun i => (y,i))
  have r := bound (xs:=L.flatMap g) a (fun p t => List.mem_flatMap.mpr
    ⟨_,c _ t,List.mem_map.mpr ⟨p.2,List.mem_iff_getElem.mpr ⟨p.2.val,by simp,by simp⟩,rfl⟩⟩)
  have l := NetRoute.flat (L:=L) (f:=g) (b:=w) (by simp [g])
  exact Nat.not_le.mpr gap (Nat.le_trans r (Nat.le_trans l (Nat.mul_le_mul_right w h)))

/-- Pins cost at most b per missing completion. The j free entries of
    the prefix distinguish rows with identical projections. -/
theorem transfer (bans : List T) (pin : T → List I) (agrees : R → I → Prop)
    (proj : R → T) (alive : R → Prop)
    (small : ∀ y ∈ bans, (pin y).length ≤ b)
    (block : ∀ y ∈ bans, ∀ x, alive x → (∀ i ∈ pin y, agrees x i) → proj x ≠ y)
    (base : ∃ x, alive x ∧ ∀ i, agrees x i)
    (test : Nat → (T → Prop) → Prop)
    (rows : ∀ Z : List I, Z.length ≤ bans.length*b →
      ∀ j, m^j < k → ∀ pattern : T → Prop, test j pattern → (∃ x, alive x ∧ (∀ i ∈ Z, agrees x i) ∧ pattern (proj x)) →
      ∃ (A : R → Prop) (code : R → Fin (m^j)), Many k A ∧
        (∀ x, A x → alive x ∧ (∀ i ∈ Z, agrees x i) ∧ pattern (proj x)) ∧
        ∀ x y, A x → A y → proj x = proj y → code x = code y → x = y) :
    ∃ Q : T → Prop, (∃ y, Q y) ∧ (∀ y, Q y → y ∉ bans) ∧
      ∀ j z, z*m^j < k →
      ∀ pattern : T → Prop, test j pattern → (∃ y, Q y ∧ pattern y) → Many (z+1) (fun y => Q y ∧ pattern y) := by
  obtain ⟨Z,h,c⟩ := protect bans pin agrees proj alive small block
  let Q := fun y => ∃ x, alive x ∧ (∀ i ∈ Z, agrees x i) ∧ proj x = y
  obtain ⟨t,n,g⟩ := base
  refine ⟨Q,⟨_,t,n,fun i _ => g i,rfl⟩,?_,?_⟩
  · rintro y ⟨x,a,e,rfl⟩
    exact c x a e
  rintro j z gap pattern kind ⟨y,⟨x,a,e,rfl⟩,p⟩
  by_cases zero : z = 0
  · subst z
    exact ⟨fun _ => proj x,fun _ => ⟨⟨x,a,e,rfl⟩,p⟩,fun _ _ _ => by omega⟩
  have cut := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < z)) gap
  obtain ⟨A,code,n,v,f⟩ := rows Z h j cut pattern kind ⟨x,a,e,p⟩
  exact project A _ proj code f (fun t i => ⟨⟨t,(v t i).1,(v t i).2.1,rfl⟩,
    (v t i).2.2⟩) n gap

theorem geometric (pos : 1 ≤ b) (j : Nat) :
    b^(j+1) ≤ (b+1)^j*(b-1)+1 := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    have a := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add,Nat.mul_one] at a
    have t : b-1 ≤ (b+1)^j*(b-1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    rw [Nat.pow_succ' (n:=j+1),Nat.pow_succ' (n:=j) (m:=b+1),Nat.mul_assoc,Nat.add_mul]
    omega

/-- In a box of side b, at most b^q holes meet a fibre of size b^(q+1). -/
theorem holes (pos : 1 ≤ b) (q j u : Nat) :
    b^(q+1+j)-u ≤ (b+1)^j*(b^(q+1)-min u (b^q)) := by
  have a := Nat.mul_le_mul_left (b^q) (geometric pos j)
  rw [←Nat.pow_add,Nat.mul_add,Nat.mul_one, Nat.mul_left_comm,
    Nat.mul_sub,Nat.mul_one,←Nat.pow_succ, Nat.succ_eq_add_one] at a
  rw [show q+1+j=q+(j+1) by omega]
  by_cases h : b^q ≤ u
  · rw [Nat.min_eq_right h]
    omega
  have t := Nat.le_mul_of_pos_left (b^q-u) (Nat.pow_pos (by omega : 0 < b+1) (n:=j))
  rw [Nat.mul_sub] at t
  rw [Nat.min_eq_left (by omega),Nat.mul_sub]
  have order := Nat.mul_le_mul_left ((b+1)^j)
    (Nat.pow_le_pow_right pos (by omega : q ≤ q+1))
  rw [Nat.mul_sub] at a
  omega
end FaceKernel

namespace FaceKernel

/-- An oversized coordinate gives at least m+1 disjoint children. A
    bounded-domain slice already pays c times the base growth. -/
theorem premium (v : Nat → Nat) (m k c start H : Nat)
    (basic : ∀ d, m^d*k ≤ v d)
    (step : ∀ d, start ≤ d+1 → m^(d+1)*c ≤ v (d+1) ∨ (m+1)*v d ≤ v (d+1))
    (boost : m^H*c ≤ (m+1)^H*k)
    (n : Nat) (depth : start ≤ n+1) :
    m^(n+H)*c ≤ v (n+H) := by
  have go (i d : Nat) (room : start ≤ d+1) :
      m^(d+i)*c ≤ v (d+i) ∨ (m+1)^i*(m^d*k) ≤ v (d+i) := by
    induction i with
    | zero => right; simpa using basic d
    | succ i ih =>
      rcases step (d+i) (by omega) with a|a
      · exact .inl a
      rcases ih with b|b
      · left
        rw [←Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) b) a
      right
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ b) a
  rcases go H n depth with a|a
  · exact a
  rw [Nat.pow_add,Nat.mul_assoc]
  rw [Nat.mul_left_comm] at a
  exact Nat.le_trans (Nat.mul_le_mul_left _ boost) a

end FaceKernel
