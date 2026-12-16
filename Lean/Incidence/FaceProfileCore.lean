import FaceIsolated

namespace FaceProfileCore
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceShortage (Band)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X : SetOf V} {b c n m d q k h : Nat}

def quota (c q k m a : Nat) := m ≤ q → k*c^m ≤ a*c^q

/-- Test the row count in every link with at most q positions still free. -/
def profile (Ω : List (SetOf V)) (c q k : Nat) : Nat → Family V → SetOf V → Prop
  | 0, C, _ => quota c q k 0 (num Ω C)
  | m+1, C, X => quota c q k (m+1) (num Ω C) ∧
    ∀ x, free C X x → profile Ω c q k m (pin C x) (put X x)

theorem sameScale {u : Nat} (hc : 0 < c) (v : q ≤ u) (a : m ≤ q) :
    profile Ω c q k m C X ↔ profile Ω c u (k*c^(u-q)) m C X := by
  have e (j n : Nat) (p : j ≤ q) : quota c q k j n ↔ quota c u (k*c^(u-q)) j n := by
    unfold quota
    rw [imp_iff_right p, imp_iff_right (Nat.le_trans p v)]
    have z : n*c^u=n*c^q*c^(u-q) := by rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le v]
    rw [z,Nat.mul_right_comm k]
    exact ⟨Nat.mul_le_mul_right _,fun l => Nat.le_of_mul_le_mul_right l (Nat.pow_pos hc)⟩
  induction m generalizing C X with
  | zero => simpa only [profile] using e 0 (num Ω C) a
  | succ m ih =>
    rw [profile,profile,e _ _ a]
    exact and_congr_right' (forall_congr' fun x => forall_congr' fun _ => ih (by omega))

theorem pad (l : m ≤ q) (f : FaceBand.fits b m n d) :
    FaceBand.fits b q (n+(b+1)*(q-m)) (d*(b+1)^(q-m)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  induction j with
  | zero => simpa using f
  | succ j ih =>
    rw [←Nat.add_assoc,Nat.mul_succ,Nat.pow_succ,←Nat.add_assoc,
      Nat.add_comm _ (b+1),←Nat.mul_assoc,Nat.mul_comm _ (b+1)]
    exact FaceBand.step (ih (by omega)) _

theorem large (r : Band b q k h) (o : Ground Ω) (g : Ground D)
    (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (l : fixed D C X m) (i : ∃ T, C T) (p : profile Ω (b+1) q k m C X) (a : q ≤ m) :
    ∃ y, free C X y ∧ b < num D (closed P (free C X) y) := by
  induction m generalizing C X with
  | zero => have := r.width; omega
  | succ m ih =>
    rw [profile] at p
    by_cases e : q=m+1
    · apply Classical.byContradiction
      intro bad
      have z := FaceConflict.paths g Ω cl ok l (b:=b)
        (fun y v => Nat.le_of_not_gt fun u => bad ⟨y,v,u⟩) o
      subst q
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_mul_le_mul_right (p.1 (Nat.le_refl _))
        (Nat.pow_pos (Nat.succ_pos _))) z) (FaceShortage.base r)
    obtain ⟨W,w⟩ := i
    obtain ⟨x,t,u⟩ := gap (D:=D) (A:=X) (B:=W) (by rw [(l _ w).2]; omega)
    have j : free C X x := ⟨⟨_,w,t⟩,u⟩
    obtain ⟨y,v,n⟩ := ih (C:=pin C x) (fun _ i => ok _ i.1) (FaceMass.next g l u)
      j.1 (p.2 x j) (by omega)
    have f : sub (free (pin C x) (put X x)) (free C X) := by
      rintro z ⟨⟨T,i,w⟩,a⟩
      exact ⟨⟨_,i.1,w⟩,fun b => a (.inl b)⟩
    exact ⟨y,f _ v,Nat.lt_of_lt_of_le n (Mass.mono D (fun _ _ t => ⟨f _ t.1,t.2⟩))⟩

theorem points (r : Band b q k h) (o : Ground Ω) (g : Ground D)
    (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (l : fixed D C X m) (i : ∃ T, C T) (p : profile Ω (b+1) q k m C X) :
    (b+1)*m ≤ num D (free C X)+h := by
  induction m generalizing C X with
  | zero => simp
  | succ m ih =>
    rw [profile] at p
    by_cases a : m+1 ≤ q
    · have z := pad a (FaceBand.path g o cl ok l i b)
      have u := p.1 a
      have v : k ≤ num Ω C*(b+1)^(q-(m+1)) := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.succ_pos b) (n:=m+1))
        rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel a]; exact u
      apply Nat.le_of_not_gt; intro y
      have e : q-(h+1)+(h+1)=q := Nat.sub_add_cancel (by have := r.width; omega)
      have j := FaceShortage.cap (q:=q-(h+1)) (h:=h+1) r.pos (by rw [e]; exact z)
        (by rw [e,Nat.mul_sub]; have := Nat.mul_le_mul_left (b+1) a; omega)
      exact Nat.not_lt_of_ge (Nat.le_trans v j) r.lo
    obtain ⟨y,j,u⟩ := large r o g cl ok l i (by rw [profile]; exact p) (by omega)
    have e := ih (C:=pin C y) (fun _ t => ok _ t.1) (FaceMass.next g l j.2) j.1 (p.2 y j)
    have := fewer (X:=X) ok y D
    rw [Nat.mul_succ]; omega

theorem scarce (r : Band b q k h) (o : Ground Ω) (g : Ground D)
    (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (l : fixed D C X m) (i : ∃ T, C T) (p : profile Ω (b+1) q k m C X)
    (lim : limit D (num D X+m) P) (small : FaceScarce.scarce D P (free C X) b) :
    (b+1)*m+m ≤ num D (free C X)+3*h := by
  induction m generalizing C X with
  | zero => simp
  | succ m ih =>
    by_cases high : ∃ x, free C X x ∧ b+1 < num D (closed P (free C X) x)
    · obtain ⟨x,j,hx⟩ := high
      have ll : limit D (num D (put X x)+m) P := by
        rw [plus g X j.2,show num D X+1+m=num D X+(m+1) by omega]; exact lim
      have f : sub (free (pin C x) (put X x)) (free C X) := by
        rintro z ⟨⟨T,a,v⟩,e⟩
        exact ⟨⟨_,a.1,v⟩,fun a => e (.inl a)⟩
      rw [profile] at p
      have u := ih (C:=pin C x) (fun _ t => ok _ t.1) (FaceMass.next g l j.2) j.1
        (p.2 x j) ll (fun _ i => small _ (comp i f))
      have := fewer (X:=X) ok x D
      rw [Nat.mul_succ]; omega
    obtain ⟨W,w⟩ := i
    have z := FacePrivate.scarce g cl ok l w lim small (c:=b+1)
      (fun x i => Nat.le_of_not_gt fun v => high ⟨x,i,v⟩)
    have := points r o g cl ok l ⟨_,w⟩ p
    rw [Nat.mul_succ _ b] at z
    rw [Nat.succ_mul,Nat.mul_comm b] at this ⊢
    omega

def facets (P : Family V) (X : SetOf V) := fun T => maximal P T ∧ sub X T

theorem nextCount (P : Family V) (X : SetOf V) (x : V) :
    pin (facets P X) x = facets P (put X x) := by
  funext T
  exact propext ⟨fun i => ⟨i.1.1,fun _ t => t.elim (i.1.2 _) (fun e => e.symm ▸ i.2)⟩,
    fun i => ⟨⟨i.1,fun _ t => i.2 _ (.inl t)⟩,i.2 _ (.inr rfl)⟩⟩

open scoped Classical

theorem charge (D : List V) (Ω : List (SetOf V)) (lim : limit D (num D X+m) P)
    (low : ∀ x, free C X x → n ≤ num Ω (pin (facets P X) x)) :
    num D (free C X)*n ≤ num Ω (facets P X)*m := by
  let f := fun (x : V) (T : SetOf V) => if step (facets P X) X x T then 1 else 0
  have a (x) : (if free C X x then 1 else 0)*n ≤ sum Ω (f x) := by
    rw [show sum Ω (f x) = num Ω (step (facets P X) X x) from indicator _ _]
    by_cases v : free C X x
    · rw [if_pos v,Nat.one_mul]
      exact Nat.le_trans (low x v) (Mass.mono Ω (fun _ _ t => ⟨t.1,t.2,v.2⟩))
    simp [v]
  have j (T) : sum D (fun x => f x T) ≤ (if facets P X T then 1 else 0)*m := by
    rw [show sum D (fun x => f x T) = num D (fun x => step (facets P X) X x T) from indicator _ _]
    by_cases p : facets P X T
    · rw [if_pos p,Nat.one_mul]
      have e := Mass.mono D (P:=fun x => step (facets P X) X x T) (Q:=rest T X)
        (fun _ _ i => i.2)
      have := lim T p.1.1
      have := splitSize D p.2
      omega
    simp [FaceMass.step,num,MoonBound.inside,p]
  have v := FaceMass.compare (D:=D) a
  rw [scale,indicator,FaceMass.flip] at v
  have u := FaceMass.compare (D:=Ω) j
  rw [scale,indicator] at u
  exact Nat.le_trans v u

theorem cheap (o : Ground Ω) (g : Ground D) (lim : limit D (num D X+m) P)
    (pos : 0 < m)
    (alt : (b+1)*m ≤ num D (free C X) ∨ ¬FaceScarce.scarce D P (free C X) b) :
    ∃ x, free C X x ∧ (b+1)*num Ω (facets P (put X x)) ≤ num Ω (facets P X) := by
  apply Classical.byContradiction; intro bad
  let n := num Ω (facets P X)/(b+1)+1
  have a : num Ω (facets P X) < (b+1)*n := by
    unfold n; rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have low (x) (i : free C X x) : n ≤ num Ω (pin (facets P X) x) := by
    rw [nextCount]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).mpr
      (by rw [Nat.mul_comm]; exact Nat.lt_of_not_ge fun u => bad ⟨_,i,u⟩)
  rcases alt with v|v
  · have z := Nat.le_trans (Nat.mul_le_mul_right n v) (charge D Ω lim low)
    rw [Nat.mul_right_comm] at z
    exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right z pos) a
  obtain ⟨A,t⟩ := Classical.not_forall.mp v
  obtain ⟨j,t⟩ := Classical.not_imp.mp t
  obtain ⟨i,t⟩ := Classical.not_imp.mp t
  obtain ⟨f,u,inj⟩ := (many g).mpr (show b+1 ≤ num D A from Nat.lt_of_not_ge t)
  have h := multiply (show 0 < n from Nat.succ_pos _) (Q:=fun y => pin (facets P X) (f y))
    (fun y => (many o).mpr (low _ (j _ (u y)))) (fun x y W p q =>
      inj _ _ (i _ _ (u x) (u y) ⟨W,p.1.1.1,p.2,q.2⟩))
  exact Nat.not_lt_of_ge ((many o).mp (BlockTools.mono (fun _ e => by
    obtain ⟨_,p⟩ := e; exact p.1) h)) a

/-- A small pinned section suffices. Its cost counts all ambient facets
    containing the pins, including any shorter than the active rows. -/
theorem reduce (r : Band b q k h) (o : Ground Ω) (g : Ground D)
    (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (l : fixed D C X m) (i : ∃ T, C T) (p : profile Ω (b+1) q k m C X)
    (lim : limit D (num D X+m) P) :
    ∃ j Y R, sub X Y ∧ num D Y+j=num D X+m ∧ sub R C ∧ (∃ T, R T) ∧
      fixed D R Y j ∧ profile Ω (b+1) q k j R Y ∧
      j ≤ 3*h-1 ∧ num D (free R Y) ≤ (b+1)*j ∧ FaceScarce.scarce D P (free R Y) b ∧
      num Ω (facets P Y)*(b+1)^m ≤ num Ω (facets P X)*(b+1)^j := by
  induction m generalizing X C with
  | zero =>
    have z : free C X=FaceBlocks.nil V := by
      funext x
      apply propext
      refine ⟨?_,fun t => t.elim⟩
      rintro ⟨⟨W,w,v⟩,n⟩
      exact n ((same g (l W w).1 (by rw [(l W w).2,Nat.add_zero])) ▸ v)
    refine ⟨0,X,C,fun _ t => t,rfl,fun _ t => t,i,l,p,by omega,by rw [z,FaceBlocks.zero]; simp,?_,Nat.le_refl _⟩
    intro A u _
    have a := Mass.mono D (fun y _ => u y)
    rw [z,FaceBlocks.zero] at a; omega
  | succ m ih =>
    by_cases a : (b+1)*(m+1) ≤ num D (free C X) ∨ ¬FaceScarce.scarce D P (free C X) b
    · obtain ⟨x,j,u⟩ := cheap o g lim (by omega : 0 < m+1) a
      have ll : num D (put X x)+m=num D X+(m+1) := by rw [plus g X j.2]; omega
      rw [profile] at p
      obtain ⟨t,Y,R,f,e,d,w,len,pr,small,n,res,cost⟩ :=
        ih (C:=pin C x) (fun _ v => ok _ v.1) (FaceMass.next g l j.2) j.1 (p.2 x j)
          (by rw [ll]; exact lim)
      refine ⟨_,_,_,fun _ v => f _ (.inl v),e.trans ll,fun _ v => (d _ v).1,w,len,pr,small,n,res,?_⟩
      rw [Nat.pow_succ,←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right (b+1) cost)
        (by rw [Nat.mul_right_comm,Nat.mul_comm _ (b+1)]; exact Nat.mul_le_mul_right _ u)
    have sc := Classical.byContradiction fun n => a (.inr n)
    have z := scarce r o g cl ok l i p lim sc
    have v : num D (free C X) < (b+1)*(m+1) := Nat.lt_of_not_ge fun n => a (.inl n)
    exact ⟨_,X,C,fun _ t => t,rfl,fun _ t => t,i,l,p,by omega,Nat.le_of_lt v,sc,Nat.le_refl _⟩
end FaceProfileCore
