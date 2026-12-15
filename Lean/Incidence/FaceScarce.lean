import FacePrivate

namespace FaceScarce
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceCube (compat used)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X U W : SetOf V} {x y : V} {d m q k c b : Nat}

def scarce (D : List V) (P : Family V) (U : SetOf V) (b : Nat) :=
  ∀ A, sub A U → group P A → num D A ≤ b

theorem high (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k) (lo : b^q < k)
    (lim : limit D (num D X+(d+q)) P) (small : scarce D P (free C X) b)
    (big : 2*(q*b) < d+q) :
    ∃ x, free C X x ∧ b+1 < num D (closed P (free C X) x) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨W,w⟩ := s.sup.ne
  have t := FacePrivate.scarce s.sup.g cl ok s.len w lim small (c:=b+1)
    (fun x i => Nat.le_of_not_gt fun h => no ⟨x,i,h⟩)
  have u := FaceConflict.vertices o cl ok s lo
  simp only [Nat.mul_succ,Nat.add_mul] at t u
  omega

theorem size (hb : 0 < b) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k) (lo : b^q < k)
    (lim : limit D (num D X+(d+q)) P) (small : scarce D P (free C X) b) :
    (d+q)*(b+2) ≤ num D (free C X)+3*(q*b) := by
  induction d generalizing C X with
  | zero =>
    have v := FaceConflict.vertices o cl ok s lo
    have t : q ≤ q*b := Nat.le_mul_of_pos_right q hb
    rw [Nat.zero_add,Nat.mul_add]; omega
  | succ d ih =>
    by_cases r : 2*(q*b) < d+1+q
    · obtain ⟨x,i,h⟩ := high o cl ok s lo lim small r
      have l : limit D (num D (put X x)+(d+q)) P := by
        rw [plus s.sup.g X i.2,show num D X+1+(d+q)=num D X+(d+1+q) by omega]; exact lim
      have f : sub (free (pin C x) (put X x)) (free C X) := by
        rintro z ⟨⟨T,p,v⟩,e⟩
        exact ⟨⟨_,p.1,v⟩,fun a => e (.inl a)⟩
      have u := ih (C:=pin C x) (fun _ t => ok _ t.1) (shrink s i) l
        (fun _ j => small _ (comp j f))
      have := fewer (X:=X) ok x D
      rw [show d+1+q=d+q+1 by omega,Nat.succ_mul]; omega
    have u := FaceConflict.vertices o cl ok s lo
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at u ⊢
    omega

theorem branch (o : Ground Ω) (ok : ∀ T, C T → maximal P T)
    (enough : ¬scarce D P (free C X) b) (g : Ground D) (pos : 0 < m)
    (low : ∀ x, free C X x → m ≤ num Ω (pin C x)) : (b+1)*m ≤ num Ω C := by
  obtain ⟨A,t⟩ := Classical.not_forall.mp enough
  obtain ⟨j,t⟩ := Classical.not_imp.mp t
  obtain ⟨i,t⟩ := Classical.not_imp.mp t
  have h : Many (b+1) A := (many g).mpr (Nat.lt_of_not_ge t)
  obtain ⟨f,r,inj⟩ := h
  have u : ∀ v, Many m (pin C (f v)) := fun v => (many o).mpr (low _ (j _ (r v)))
  apply (many o).mp
  apply BlockTools.mono (fun _ e => ?_) (multiply pos u (fun x y W p q =>
    inj _ _ (i _ _ (r x) (r y) ⟨W,(ok _ p.1).1,p.2,q.2⟩)))
  obtain ⟨_,a⟩ := e
  exact a.1

theorem growth (hb : 0 < b) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X (d+1) q k) (lo : b^q < k)
    (lim : limit D (num D X+(d+1+q)) P) (big : 3*(q*b) ≤ d+1+q)
    (pos : 0 < m) (low : ∀ x, free C X x → m ≤ num Ω (pin C x)) :
    (b+1)*m ≤ num Ω C := by
  by_cases t : scarce D P (free C X) b
  · have l := size hb o cl ok s lo lim t
    have v : (d+1+q)*(b+1) ≤ num D (free C X) := by
      rw [show b+2=b+1+1 by omega,Nat.mul_succ] at l
      omega
    have a := Nat.le_trans (Nat.mul_le_mul_right m v) (pay Ω s low)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d+1+q by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm (d+1+q) (num Ω C)]
    exact a
  exact branch o ok t s.sup.g pos low

theorem active (hb : 0 < b) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k) (lo : b^q < k)
    (lim : limit D (num D X+(d+q)) P) :
    (b+1)^(d-3*(q*b))*k ≤ num Ω C := by
  induction d generalizing C X with
  | zero => simpa using (many o).mp (rows s)
  | succ d ih =>
    by_cases big : 3*(q*b) ≤ d
    · rw [show d+1-3*(q*b)=d-3*(q*b)+1 by omega,Nat.pow_succ',Nat.mul_assoc]
      apply growth hb o cl ok s lo lim (by omega)
        (Nat.mul_pos (Nat.pow_pos (by omega)) (by have := s.sup.hk; omega))
      intro x i
      apply ih (fun _ t => ok _ t.1) (shrink s i)
      rw [plus s.sup.g X i.2,show num D X+1+(d+q)=num D X+(d+1+q) by omega]
      exact lim
    rw [show d+1-3*(q*b)=0 by omega,Nat.pow_zero,Nat.one_mul]
    exact (many o).mp (rows s)
end FaceScarce
