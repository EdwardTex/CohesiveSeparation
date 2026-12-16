import FaceBand
import FaceScarce

namespace FaceShortage
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X : SetOf V} {b n a m d q k h : Nat}

/-- An integer supporting line at consecutive integers b and b+1. -/
theorem cap (hb : 0 < b) (v : FaceBand.fits b (q+h) n a) (l : n+h ≤ (b+1)*(q+h)) :
    a ≤ b^h*(b+1)^q := by
  have z := FaceBand.pad v (show n ≤ b*(q+h)+q by rw [Nat.succ_mul] at l; omega)
  unfold FaceBand.fits at z
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_pow,Nat.pow_add (b+1),Nat.pow_mul,
    Nat.pow_add b q h] at z
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (Nat.pow_pos hb (n:=b)) (n:=q+h)) (Nat.pow_pos hb (n:=q)))
    (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos b) (n:=b)) (n:=q+h)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))

structure Band (b q k h : Nat) : Prop where
  pos : 0 < b
  width : h < q
  lo : b^(h+1)*(b+1)^(q-(h+1)) < k

theorem base (r : Band b q k h) : b^q < k := by
  have := r.width
  apply Nat.lt_of_le_of_lt _ r.lo
  have e := Nat.mul_le_mul_left (b^(h+1)) (Nat.pow_le_pow_left
    (Nat.le_succ b) (q-(h+1)))
  rwa [←Nat.pow_add, Nat.add_sub_of_le (by omega : h+1 ≤ q)] at e

theorem points (r : Band b q k h) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k) :
    (b+1)*(d+q) ≤ num D (free C X)+h := by
  induction d generalizing C X with
  | zero =>
    rw [Nat.zero_add]
    have l := s.len
    rw [Nat.zero_add] at l
    have z := FaceBand.path s.sup.g o cl ok l s.sup.ne b
    have e : q-(h+1)+(h+1)=q := Nat.sub_add_cancel (by have := r.width; omega)
    apply Nat.le_of_not_gt; intro t
    have u := cap (q:=q-(h+1)) (h:=h+1) r.pos (by rw [e]; exact z)
      (by rw [e]; omega)
    exact Nat.not_lt_of_ge (Nat.le_trans ((many o).mp (rows s)) u) r.lo
  | succ d ih =>
    obtain ⟨x,i,j⟩ := large o cl ok s (base r)
    have u := ih (C:=pin C x) (fun _ v => ok _ v.1) (shrink s i)
    have := fewer (X:=X) ok x D
    rw [show d+1+q=d+q+1 by omega,Nat.mul_succ]
    omega

/-- A residue with no full conflict group has few slots, even with extra vertices. -/
theorem scarce (r : Band b q k h) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k)
    (lim : limit D (num D X+(d+q)) P) (small : FaceScarce.scarce D P (free C X) b) :
    (b+1)*(d+q)+d+q ≤ num D (free C X)+h+max q (2*h) := by
  induction d generalizing C X with
  | zero =>
    have := points r o cl ok s
    omega
  | succ d ih =>
    by_cases high : ∃ x, free C X x ∧ b+1 < num D (closed P (free C X) x)
    · obtain ⟨x,i,hx⟩ := high
      have l : limit D (num D (put X x)+(d+q)) P := by
        rw [plus s.sup.g X i.2,show num D X+1+(d+q)=num D X+(d+1+q) by omega]; exact lim
      have f : sub (free (pin C x) (put X x)) (free C X) := by
        rintro z ⟨⟨T,p,v⟩,e⟩
        exact ⟨⟨_,p.1,v⟩,fun a => e (.inl a)⟩
      have u := ih (C:=pin C x) (fun _ t => ok _ t.1) (shrink s i) l
        (fun _ j => small _ (comp j f))
      have := fewer (X:=X) ok x D
      rw [show d+1+q=d+q+1 by omega,Nat.mul_succ]; omega
    obtain ⟨W,w⟩ := s.sup.ne
    have z := FacePrivate.scarce s.sup.g cl ok s.len w lim small (c:=b+1)
      (fun x i => Nat.le_of_not_gt fun v => high ⟨x,i,v⟩)
    have := points r o cl ok s
    rw [Nat.mul_succ _ b] at z
    rw [Nat.succ_mul,Nat.mul_comm b] at this ⊢
    omega
end FaceShortage
