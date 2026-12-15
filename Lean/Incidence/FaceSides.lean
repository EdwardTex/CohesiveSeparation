import FaceBinomial

namespace FaceSides
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceFront FaceMass Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {C : Family V} {A B : SetOf V} {x y z : V} {k c r : Nat}

def pair (x y : V) := put (put (nil V) x) y
def adj (C : Family V) (x y : V) := x ≠ y ∧ C (pair x y)
def independent (C : Family V) (A : SetOf V) := ∀ x y, A x → A y → ¬adj C x y

theorem one (g : Ground D) (x : V) : num D (put (nil V) x)=1 := by
  rw [plus g _ (fun t => t),FaceBlocks.zero]

theorem inside : pair x y z ↔ z=x ∨ z=y := by simp [pair,put,nil]

theorem twins (g : Ground D) (e : x ≠ y) : num D (pair x y)=2 := by
  unfold pair
  rw [plus g _ (fun h => h.elim False.elim (Ne.symm e)),one g]

theorem sym (p : adj C x y) : adj C y x := by
  have eq : pair y x = pair x y := by funext v; simp only [inside,or_comm]
  exact ⟨Ne.symm p.1,eq.symm ▸ p.2⟩

theorem endpt (p : adj C x y) : used C y := ⟨_,p.2,.inr rfl⟩

theorem neighbors (s : Node D C (nil V) 1 1 k) (u : used C x) : Many k (adj C x) := by
  have g := s.sup.g
  obtain ⟨W,t,i⟩ := u
  have m := s.sup.rows (put (nil V) x) ⟨W,t,fun _ p => p.elim False.elim (fun e => e.symm ▸ i)⟩
    (by rw [one g]; omega)
  apply mapMany (fun T y => T=pair x y) _ (fun _ _ _ p q => p.trans q.symm) m
  rintro T ⟨a,j⟩
  have l := (FaceSpread.rows s _ a).2
  obtain ⟨y,v,n⟩ := gap (D:=D) (A:=put (nil V) x) (B:=T) (by rw [one g]; omega)
  have e : x ≠ y := fun f => n (.inr f.symm)
  have eq : pair x y=T := same g (fun _ b => b.elim (j _) (fun r => r.symm ▸ v))
    (by rw [twins g e,l])
  exact ⟨_,⟨e,eq.symm ▸ a⟩,eq.symm⟩

theorem different (i : independent C A) (a : A x) (b : A y)
    (u : adj C x z) {v : V} (f : pair x z=pair y v) : x=y := by
  have h : pair x z y := by rw [f]; exact inside.mpr (.inl rfl)
  rcases inside.mp h with t|t
  · exact t.symm
  exact (i _ _ a (t ▸ b) u).elim

theorem pay (g : Ground D) (i : independent C A) (l : num D A=c)
    (h : ∀ x, A x → Many r (fun y => adj C x y ∧ ¬ B y))
    (b : ∀ x, A x → ¬B x) :
    Many (c*r) (fun W => C W ∧ sub W (fun v => ¬B v) ∧ ∃ x, A x ∧ W x) := by
  by_cases t : r=0
  · rw [t,Nat.mul_zero]; exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨f,m,d⟩ := (many g).mpr (Nat.le_of_eq l.symm)
  let Q := fun a W => ∃ y, (adj C (f a) y ∧ ¬B y) ∧ W=pair (f a) y
  have atIndex (a) : Many r (Q a) := by
    apply mapMany (fun y W => adj C (f a) y ∧ W=pair (f a) y) _ _ (h _ (m a))
    · exact fun y p => ⟨_,⟨_,p,rfl⟩,p.1,rfl⟩
    rintro y z W ⟨u,rfl⟩ ⟨_,e⟩
    have j : pair (f a) z y := by rw [← e]; exact .inr rfl
    exact (inside.mp j).resolve_left (Ne.symm u.1)
  have dis (a j W) (p : Q a W) (q : Q j W) : a=j := by
    obtain ⟨_,u,rfl⟩ := p
    obtain ⟨_,_,e⟩ := q
    exact d _ _ (different i (m a) (m j) u.1 e)
  apply BlockTools.mono _ (multiply (by omega) atIndex dis)
  rintro _ ⟨a,y,⟨u,j⟩,rfl⟩
  refine ⟨u.2,?_,_,m a,inside.mpr (.inl rfl)⟩
  intro v h
  rcases inside.mp h with rfl|rfl
  · exact b _ (m a)
  exact j

/-- Two independent sets suffice. First charge all edges at A, then
    the edges at B whose opposite endpoint lies outside A. -/
theorem sides (s : Node D C (nil V) 1 1 k) (pos : 1 ≤ c)
    (pick : ∀ x, used C x → ∃ A, sub A (adj C x) ∧ independent C A ∧ num D A=c) :
    Many (c*k+c*(k-c)) C := by
  have g := s.sup.g
  obtain ⟨W,t⟩ := s.sup.ne
  obtain ⟨x,v,_⟩ := gap (D:=D) (A:=nil _) (B:=W)
    (by rw [FaceBlocks.zero,(FaceSpread.rows s _ t).2]; omega)
  obtain ⟨A,i,j,l⟩ := pick x ⟨_,t,v⟩
  obtain ⟨y,r,_⟩ := gap (D:=D) (A:=nil _) (B:=A) (by rw [FaceBlocks.zero,l]; omega)
  obtain ⟨B,u,w,e⟩ := pick y (endpt (i _ r))
  have left := pay g (B:=nil _) j l (r:=k) (fun _ a =>
    BlockTools.mono (fun _ t => ⟨t,fun p => p⟩) (neighbors s (endpt (i _ a)))) (fun _ _ t => t)
  have right := pay g (B:=A) w e (r:=k-c) (by
    intro z h
    have a := (many g).mp (neighbors s (endpt (u _ h)))
    have m : num D (adj C z) ≤ num D A + num D (fun v => adj C z v ∧ ¬A v) := by
      apply Mass.union
      intro v _ p
      by_cases f : A v
      · exact .inl f
      exact .inr ⟨p,f⟩
    exact (many g).mpr (by omega)) (fun _ h p => j _ _ r p (u _ h))
  apply FaceCube.join left right _ (fun _ a => a.1) (fun _ a => a.1)
  rintro W ⟨_,_,z,a,b⟩ h
  exact h.2.1 _ b a
end FaceSides
