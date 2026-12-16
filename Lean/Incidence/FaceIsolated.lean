import FaceShortage

namespace FaceIsolated
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceCube (compat)
open FacePrivate (onlyAt)
open FaceShortage (Band)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X U R A B : SetOf V} {b c n m d q k h z t : Nat}

/-- An isolated conflict clique, avoiding all of A. -/
def block (D : List V) (P : Family V) (U A : SetOf V) (c : Nat) :=
  ∃ B, sub B U ∧ num D B=c ∧ group P B ∧ (∀ y, B y → ¬A y) ∧
    ∀ y, B y → sub (closed P U y) B

theorem low (g : Ground D) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k)
    (lim : limit D (num D X+(d+q)) P)
    (size : (b+1)*(d+q) ≤ num D (free C X)+h)
    (deg : ∀ x, free C X x → num D (closed P (free C X) x) ≤ b+1)
    (l : 2*h+num D A < d+q) : block D P (free C X) A (b+1) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨W,w⟩ := s.sup.ne
  let F := free C X
  let R := rest W X
  have hitY (y) (i : F y) : ∃ x, closed P R y x := by
    obtain ⟨x,a,p⟩ := hit cl ok (fun _ u => (s.len _ u).1) i w
    exact ⟨_,⟨p,a.1.2⟩,a.2⟩
  have a (x) (_ : R x) : num D (fun y => onlyAt P F R x y ∧ ¬A y) ≤ b := by
    apply Nat.le_of_not_gt
    intro v
    let G := fun y => onlyAt P F R x y ∧ ¬A y
    have f : sub G F := fun _ i => i.1.1
    have j : group P G := fun y z i t => FacePrivate.privateGroup g cl ok s.len w lim x y z
      i.1 t.1
    have e (y) (i : G y) : closed P F y=G := by
      have a : sub G (closed P F y) := fun z p => ⟨f _ p,Classical.or_iff_not_imp_left.mpr
        (fun ne r => ne (j y z i p r))⟩
      exact (same g a (Nat.le_antisymm (Mass.mono D (fun _ _ => a _))
        (Nat.le_trans (deg y (f _ i)) v))).symm
    obtain ⟨y,i,_⟩ := gap (D:=D) (A:=FaceBlocks.nil _) (B:=G)
      (by rw [FaceBlocks.zero]; unfold G; omega)
    have t := deg y (f _ i)
    change num D (closed P F y) ≤ b+1 at t
    rw [e y i] at t
    exact no ⟨G,f,Nat.le_antisymm t v,j,fun _ p => p.2,fun y p => by rw [e y p]; exact fun _ t => t⟩
  have v := FacePrivate.countExcept g hitY a (c:=b+1) (fun x p => deg x ⟨⟨_,w,p.1⟩,p.2⟩)
  have e : num D R=d+q := by
    have := splitSize D (s.len _ w).1
    have := (s.len _ w).2
    unfold R; omega
  unfold F at v
  rw [e,Nat.mul_succ _ b] at v
  rw [Nat.succ_mul,Nat.mul_comm b] at size
  omega

def touched (P : Family V) (U B : SetOf V) := fun y => ∃ x, B x ∧ closed P U x y

theorem cover (g : Ground D) (f : sub B U)
    (deg : ∀ x, U x → num D (closed P U x) ≤ z) :
    num D (touched P U B) ≤ num D B*z := by
  apply Mass.massCover D (MoonBound.inside D B) _ (closed P U)
  · rintro _ _ ⟨x,i,h⟩
    exact ⟨x,Mass.mem.mpr ⟨g.all _,i⟩,h⟩
  exact fun x v => Nat.le_trans (Mass.mono D (fun _ _ j => j.2)) (deg _ (f _ (Mass.mem.mp v).2))

theorem restore (f : sub R U)
    (a : block D P R (union A (touched P U (rest U R))) c) :
    block D P U A c := by
  obtain ⟨B,u,v,j,n,e⟩ := a
  refine ⟨_,comp u f,v,j,fun y i p => n _ i (.inl p),?_⟩
  intro y i x b
  by_cases p : R x
  · exact e _ i _ ⟨p,b.2⟩
  exact (n _ i (.inr ⟨_,⟨b.1,p⟩,f _ (u _ i),b.2.imp Eq.symm (fun t v => t (FaceCube.flip v))⟩)).elim

def cost (c z : Nat) := 1+(c+1)*z

theorem spend {v t' : Nat} (a : v+t' ≤ c+t) (e : t' < t) (z : Nat) :
    1+v*z+t'*cost c z ≤ t*cost c z := by
  have l : v+t'*(c+1) ≤ t*(c+1) := by
    have s := Nat.mul_le_mul_right c e
    rw [Nat.succ_mul] at s
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  have u := Nat.mul_le_mul_right z l
  rw [Nat.add_mul,Nat.mul_assoc t',Nat.mul_assoc t] at u
  unfold cost
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem find (r : Band b q k h) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C X d q k)
    (lim : limit D (num D X+(d+q)) P)
    (sz : num D (free C X)+h ≤ (b+1)*(d+q)+t)
    (dep : t < d) (cap : b+1+t ≤ z)
    (l : 2*h+num D A+t*cost (b+1) z < d+q) :
    block D P (free C X) A (b+1) := by
  induction d generalizing X C A t with
  | zero => omega
  | succ d ih =>
    have budget (x) (i : free C X x) :
        num D (closed P (free C X) x) ≤ z := by
      have v := FaceShortage.points r o cl (C:=pin C x) (fun _ j => ok _ j.1) (shrink s i)
      have u := fewer (X:=X) ok x D
      rw [show d+1+q=d+q+1 by omega,Nat.mul_succ] at sz
      omega
    by_cases high : ∃ x, free C X x ∧ b+1 < num D (closed P (free C X) x)
    · obtain ⟨x,i,hx⟩ := high
      let R := free (pin C x) (put X x)
      let U := free C X
      have f : sub R U := by
        rintro y ⟨⟨T,p,v⟩,e⟩
        exact ⟨⟨_,p.1,v⟩,fun a => e (.inl a)⟩
      have y := shrink s i
      have v : (b+1)*(d+q) ≤ num D R+h :=
        FaceShortage.points r o cl (fun _ j => ok _ j.1) y
      let j := num D R+h-(b+1)*(d+q)
      have eq : num D R+h=(b+1)*(d+q)+j := (Nat.add_sub_of_le v).symm
      have bnd : num D R + num D (closed P U x) ≤ num D U := fewer ok x D
      change num D U+h ≤ _ at sz
      change b+1 < num D (closed P U x) at hx
      rw [show d+1+q=d+q+1 by omega,Nat.mul_succ] at sz
      have small : j < t := by omega
      have u := splitSize D f
      have pay := spend (c:=b+1) (v:=num D (rest U R)) (by omega) small z
      have ne := cover s.sup.g (B:=rest U R) (fun _ p => p.1) budget
      have a : num D (union A (touched P U (rest U R))) ≤ num D A + num D (touched P U (rest U R)) :=
        Mass.union D (fun _ _ u => u)
      have lim' : limit D (num D (put X x)+(d+q)) P := by
        rw [plus s.sup.g X i.2,show num D X+1+(d+q)=num D X+(d+1+q) by omega]; exact lim
      apply restore f
      apply ih (fun _ p => ok _ p.1) y lim' (t:=j) (Nat.le_of_eq eq) (by omega) (by omega)
      change num D (touched P U (rest U R)) ≤ _ at ne
      omega
    exact low s.sup.g cl ok s lim (FaceShortage.points r o cl ok s)
      (fun x i => Nat.le_of_not_gt fun h => high ⟨x,i,h⟩) (by omega)
end FaceIsolated
