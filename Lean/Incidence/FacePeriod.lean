import FaceFork

namespace FacePeriod
open DeltaFamily FaceCount FaceSlope FaceMix FaceColumns Cone FaceTernary
open FaceCube (used)
open FaceMass (many pin)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C R : Family V}
  {d k n t : Nat} {a b c x y z u v : V} {X W : SetOf V}

open FaceFork
open FaceTight (tight)
variable {j l q : Nat} {P : Family V} {E : SetOf V}

theorem impossible (o : Ground Ω) (s : Site D C (2*t+1) k) (u : dense C)
    (h : tight C) (l : ∀ x, ¬fork C x) (f : room D C X (2*t+1+2*j))
    (big : 2*3^j < 3*k) : False := by
  have safe : FaceTight.safe C C X := fun _ _ _ q i => (fresh u q f i).elim
  have m := FaceTight.capacity (n:=j+t) s.sup.g o s.block u h l (reflSub C) safe
    (fun _ i => ⟨(f _ i).1,by have := (f _ i).2; omega⟩)
  have p := Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (by decide : 0 < 3) (n:=t))
  rw [Nat.mul_assoc,Nat.mul_assoc] at p
  rw [Nat.pow_add] at m
  have := (FaceTernary.base (D:=D) (k:=k) o t).2 _ s
  omega

/-- Level zero is the basic bound. Each of three enhancements charges
    a fourth branch, or uses up two further positions in a forced section. -/
theorem improve (o : Ground Ω) (s : Site D C (2*t+1) k)
    (f : room D C X (2*t+1+2*j)) (big : 2*3^j < 3*k)
    (level : l ≤ 3) (time : l+j ≤ t) :
    (9+l)*(k*3^t) ≤ 6*num Ω C := by
  induction t using Nat.strongRecOn generalizing C X j l with
  | ind t ih =>
    cases l with
    | zero =>
      have := (FaceTernary.base (D:=D) (k:=k) o t).2 _ s
      omega
    | succ l =>
      cases j with
      | zero => exact (spare s f).elim
      | succ j =>
        have ceiling : (9+(l+1))*(k*3^t) ≤ 12*(k*3^t) :=
          Nat.mul_le_mul_right _ (by omega)
        by_cases u : dense C
        case neg =>
          have := both Ω u (fun _ i => (FaceTernary.base (D:=D) (k:=k) o t).1 _ (next s i))
          omega
        obtain ⟨r,rfl⟩ : ∃ r, t=r+2 := ⟨t-2,by omega⟩
        rw [Nat.pow_succ,←Nat.mul_assoc k]
        by_cases h : tight C
        · by_cases b : ∃ a, fork C a
          case neg => exact (impossible o s u h (fun x p => b ⟨x,p⟩) f big).elim
          obtain ⟨a,b,c,x,y,p,q,z⟩ := b
          have cst := charge (t:=r+1) o (by rw [show 2*(r+1)+3=2*(r+2)+1 by omega]; exact s) p q z
          rw [show 2*(r+2)+1+2*(j+1)=2*(r+1)+1+2*j+4 by omega] at f
          have room' := forced s.sup.g u h p q z f
          rw [show 2*(r+2)+1=2*(r+1)+1+2 by omega] at s
          have sub := ih (r+1) (by omega) (two s (u _ _ p.2.1 p.2.2.1)) room'
            (by rw [Nat.pow_succ] at big; omega) level (by omega)
          have low := Nat.mul_le_mul_right (k*3^(r+1)) (show 9+(l+1) ≤ 12 by omega)
          rw [←Nat.mul_assoc (9+(l+1))]
          omega
        obtain ⟨a,b,c,W,p,w,i,j'⟩ := loose h
        have add := extra (t:=r) o (by rw [show 2*r+1+4=2*(r+2)+1 by omega]; exact s) p w i j'
        rw [show 2*(r+2)+1+2*(j+1)=2*(r+1)+1+2*(j+1)+2 by omega] at f
        rw [show 2*(r+2)+1=2*(r+1)+1+2 by omega] at s
        have part {x y z} (q : triple C x y z) :=
          ih (r+1) (by omega) (two s (u _ _ q.2.1 q.2.2.1)) (shrink s.sup.g u q f)
            big (l:=l) (by omega) (by omega)
        have := part p
        have := part (swap p)
        have := part (swap (flip p))
        have := split Ω p
        rw [←Nat.mul_assoc (9+(l+1)),show 9+(l+1)=9+l+1 by omega,Nat.succ_mul]
        have eq : k*3^(r+1)=k*3^r*3 := by rw [Nat.pow_succ,Nat.mul_assoc]
        omega
end FacePeriod

namespace FacePeriod
open DeltaFamily FaceCount FaceSlope FaceMix FaceColumns Cone FaceTernary
open FaceCube (used)
open FaceMass (many pin)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C R : Family V}
  {d k n t : Nat} {a b c x y z u v : V} {X W : SetOf V}

open FaceLink FaceBranch FaceProduct FaceShadow FaceFork
variable {q j : Nat} {P : Family V} {E : SetOf V}

theorem unpack (g : Ground D) (her : hereditary P) (l : limit D (d+q) (link P E))
    (h : bounded D 3 (link P E)) (hk : 2 ≤ k)
    (c : gain P D E (num D E+d) (num D E+(d+q)) k) :
    ∃ C, Site D C d k ∧ room D C (FaceBlocks.nil V) (d+q) ∧ sub C (maximal (link P E)) := by
  obtain ⟨C,s,a⟩ := FaceJump.unpack g l hk (certificate.mp (extract her c))
  obtain ⟨W,p⟩ := s.ne
  have ok : sub C (maximal (link P E)) := fun _ t => (a _ t).1
  have w := ofWidth g (FaceLink.down her) h ⟨W,(ok _ p).1⟩
  exact ⟨C,⟨s,fun _ i _ => blocker w ok i⟩,fun _ i =>
    ⟨fun _ t => t.elim,by rw [(a _ i).2]; omega⟩,ok⟩

theorem even (g : Ground D) (her : hereditary P) (l : limit D (2*t+q) (link P E))
    (h : bounded D 3 (link P E)) (hk : 2 ≤ k)
    (c : gain P D E (num D E+2*t) (num D E+(2*t+q)) k) :
    Many (k*3^t) (birth P E) := by
  obtain ⟨C,s,_,ok⟩ := unpack g her l h hk c
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  rw [FaceLink.count]
  exact BlockTools.mono ok ((many o).mpr ((FaceTernary.base (D:=D) (k:=k) o t).1 _ s))

theorem odd (g : Ground D) (her : hereditary P) (l : limit D (2*t+1+q) (link P E))
    (h : bounded D 3 (link P E)) (hk : 2 ≤ k)
    (c : gain P D E (num D E+(2*t+1)) (num D E+(2*t+1+q)) k) :
    Many ((3*(k*3^t)+1)/2) (birth P E) := by
  obtain ⟨C,s,_,ok⟩ := unpack g her l h hk c
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  rw [FaceLink.count]
  have := (FaceTernary.base (D:=D) (k:=k) o t).2 _ s
  exact BlockTools.mono ok ((many o).mpr (by omega))

theorem promotion (g : Ground D) (her : hereditary P) (l : limit D (2*t+1+q) (link P E))
    (h : bounded D 3 (link P E)) (hk : 2 ≤ k) (gap : q ≤ 2*j)
    (big : 2*3^j < 3*k) (time : j+3 ≤ t)
    (c : gain P D E (num D E+(2*t+1)) (num D E+(2*t+1+q)) k) :
    Many (2*(k*3^t)) (birth P E) := by
  obtain ⟨C,s,f,ok⟩ := unpack g her l h hk c
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  have f' : room D C (FaceBlocks.nil V) (2*t+1+2*j) :=
    fun _ p => ⟨(f _ p).1,by have := (f _ p).2; omega⟩
  have := improve o s f' big (by decide : 3 ≤ 3) (by omega)
  rw [FaceLink.count]
  exact BlockTools.mono ok ((many o).mpr (by omega))
end FacePeriod
