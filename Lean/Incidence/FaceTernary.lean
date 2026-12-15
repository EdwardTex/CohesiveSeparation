import FaceFront
import FaceOdd

namespace FaceTernary
open DeltaFamily FaceCount FaceSlope FaceMix FaceColumns Cone
open FaceCube (used)
open FaceMass (many pin)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C R : Family V}
  {d k n t : Nat} {a b c x y z : V}

def dense (C : Family V) := ∀ x y, used C x → used C y → ∃ W, pair C x y W
def blocks (C : Family V) := ∀ W, C W → ∀ x, used C x → ¬W x →
  ∃ y z, W y ∧ W z ∧ triple C x y z

structure Site (D : List V) (C : Family V) (d k : Nat) : Prop where
  sup : Supported D C d k
  block : blocks C

theorem next (s : Site D C (d+1) k) (u : used C x) :
    Site D (pin C x) d k := by
  refine ⟨descend s.sup u,?_⟩
  rintro W ⟨p,i⟩ a ⟨U,h,j⟩ e
  obtain ⟨y,z,l,m,f⟩ := s.block W p a ⟨_,h.1,j⟩ e
  exact ⟨y,z,l,m,⟨_,h,j⟩,⟨_,⟨p,i⟩,l⟩,⟨_,⟨p,i⟩,m⟩,
    fun ⟨_,q,r,v,w⟩ => ban f q.1 r v w⟩

theorem two (s : Site D C (d+2) k) (o : ∃ W, pair C x y W) :
    Site D (pair C x y) d k := by
  obtain ⟨W,p,i,j⟩ := o
  have m := next (next s (x:=x) ⟨W,p,i⟩) (x:=y) ⟨W,⟨p,i⟩,j⟩
  rwa [show pin (pin C x) y = pair C x y by funext T; simp [pin,pair,and_assoc]] at m

theorem three (s : Site D C (d+3) k) (o : occurs3 C x y z) :
    Site D (cell C x y z) d k := by
  obtain ⟨W,p,i,j,l⟩ := o
  have m := next (two s (x:=x) (y:=y) ⟨W,p,i,j⟩) (x:=z) ⟨W,⟨p,i,j⟩,l⟩
  rwa [show pin (pair C x y) z = cell C x y z by funext T; simp [pin,pair,cell,and_assoc]] at m

theorem mass (o : Ground Ω) (s : Site D C d k) : k ≤ num Ω C :=
  (many o).mp (BlockTools.weaken (by omega : k ≤ d+k) (basic s.sup))

theorem conflict (o : Ground Ω) (h : blocks C) (m : 2 ≤ num Ω C) :
    ∃ a b c, triple C a b c := by
  obtain ⟨U,W,p,q,e⟩ := HubTruss.pair ((many o).mpr m)
  apply Classical.byContradiction
  intro no
  have sub' (A B) (i : C A) (j : C B) : sub A B := by
    intro v u
    apply Classical.byContradiction
    intro n
    obtain ⟨y,z,_,_,f⟩ := h B j v ⟨_,i,u⟩ n
    exact no ⟨_,_,_,f⟩
  exact e (antisym (sub' U W p q) (sub' W U q p))

theorem split (Ω : List (SetOf V)) (h : triple C a b c) :
    num Ω (pair C a b) + num Ω (pair C a c) + num Ω (pair C b c) +
      num Ω (fun W => C W ∧ ¬W a ∧ ¬W b) ≤ num Ω C := by
  have l : num Ω (pair C a b) + num Ω (pair C a c) ≤ num Ω (pin C a) :=
    Mass.disj Ω (fun _ _ p q => ban h p.1 p.2.1 p.2.2 q.2.2)
      (fun _ _ p => ⟨p.1,p.2.1⟩) (fun _ _ p => ⟨p.1,p.2.1⟩)
  have m : num Ω (pair C b c) + num Ω (fun W => C W ∧ ¬W a ∧ ¬W b) ≤
      num Ω (fun W => C W ∧ ¬W a) :=
    Mass.disj Ω (fun _ _ p q => q.2.2 p.2.1)
      (fun _ _ p => ⟨p.1,fun i => ban h p.1 i p.2.1 p.2.2⟩)
      (fun _ _ p => ⟨p.1,p.2.1⟩)
  have v : num Ω (pin C a) + num Ω (fun W => C W ∧ ¬W a) ≤ num Ω C :=
    Mass.disj Ω (fun _ _ p q => q.2 p.2) (fun _ _ p => p.1) (fun _ _ p => p.1)
  omega

theorem both (Ω : List (SetOf V)) (f : ¬dense C)
    (l : ∀ x, used C x → n ≤ num Ω (pin C x)) : 2*n ≤ num Ω C := by
  unfold dense at f
  obtain ⟨x,f⟩ := Classical.not_forall.mp f
  obtain ⟨y,f⟩ := Classical.not_forall.mp f
  obtain ⟨i,f⟩ := Classical.not_imp.mp f
  obtain ⟨j,f⟩ := Classical.not_imp.mp f
  have b : num Ω (pin C x) + num Ω (pin C y) ≤ num Ω C :=
    Mass.disj Ω (fun W _ p q => f ⟨W,p.1,p.2,q.2⟩)
      (fun _ _ p => p.1) (fun _ _ p => p.1)
  have := l x i
  have := l y j
  omega

theorem first (o : Ground Ω) (s : Site D C 1 k) : 3*k ≤ 2*num Ω C := by
  obtain ⟨a,b,c,h⟩ := conflict o s.block (Nat.le_trans s.sup.hk (mass o s))
  have freq (x) (u : used C x) := mass o (next s u)
  have p := freq a h.1
  have q := freq b h.2.1
  have r := freq c h.2.2.1
  have f : num Ω (pin C a) ≤ num Ω (pair C a b) + num Ω (fun W => C W ∧ ¬W b) :=
    Mass.union Ω fun W _ i => by
      by_cases u : W b
      · exact .inl ⟨i.1,i.2,u⟩
      exact .inr ⟨i.1,u⟩
  have g : num Ω (pin C b) + num Ω (fun W => C W ∧ ¬W b) ≤ num Ω C :=
    Mass.disj Ω (fun _ _ i j => j.2 i.2) (fun _ _ i => i.1) (fun _ _ i => i.1)
  have t : num Ω (pin C c) + num Ω (pair C a b) ≤ num Ω C :=
    Mass.disj Ω (fun _ _ i j => ban h j.1 j.2.1 j.2.2 i.2)
      (fun _ _ i => i.1) (fun _ _ i => i.1)
  omega

theorem base (o : Ground Ω) (t : Nat) :
    (∀ C, Site D C (2*t) k → k*3^t ≤ num Ω C) ∧
    (∀ C, Site D C (2*t+1) k → 3*(k*3^t) ≤ 2*num Ω C) := by
  induction t with
  | zero => simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one]; exact ⟨fun _ => mass o,fun _ => first o⟩
  | succ t ih =>
    rw [Nat.mul_succ,Nat.pow_succ,←Nat.mul_assoc]
    have even (C) (s : Site D C (2*t+2) k) : k*3^t*3 ≤ num Ω C := by
      by_cases u : dense C
      · obtain ⟨a,b,c,h⟩ := conflict o s.block (Nat.le_trans s.sup.hk (mass o s))
        have := split Ω h
        have := ih.1 _ (two s (u _ _ h.1 h.2.1))
        have := ih.1 _ (two s (u _ _ h.1 h.2.2.1))
        have := ih.1 _ (two s (u _ _ h.2.1 h.2.2.1))
        omega
      have := both Ω u (n:=(k*3^t*3+1)/2) (fun _ j => by
        have := ih.2 _ (next s j); omega)
      omega
    refine ⟨even,?_⟩
    intro C s
    by_cases u : dense C
    · obtain ⟨a,b,c,h⟩ := conflict o s.block (Nat.le_trans s.sup.hk (mass o s))
      rw [show 2*t+2+1=2*t+1+2 by omega] at s
      have := split Ω h
      have := ih.2 _ (two s (u _ _ h.1 h.2.1))
      have := ih.2 _ (two s (u _ _ h.1 h.2.2.1))
      have := ih.2 _ (two s (u _ _ h.2.1 h.2.2.1))
      omega
    have := both Ω u (fun _ j => even _ (next s j))
    omega
end FaceTernary
