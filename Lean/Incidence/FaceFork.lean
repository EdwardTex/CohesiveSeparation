import FaceTight

namespace FaceFork
open DeltaFamily FaceCount FaceSlope FaceMix FaceColumns Cone FaceTernary
open FaceCube (used)
open FaceMass (many pin)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C R : Family V}
  {d k n t : Nat} {a b c x y z u v : V} {X W : SetOf V}

open FaceTight (tight)

def room (D : List V) (C : Family V) (X : SetOf V) (n : Nat) :=
  ∀ W, C W → sub X W ∧ num D W ≤ num D X + n

theorem spare (s : Site D C d k) (f : room D C X d) : False := by
  obtain ⟨W,p⟩ := s.sup.ne
  have i := (f W p).1
  have l := (f W p).2
  have z := splitSize D i
  have u := s.sup.rows (rest W X) ⟨W,p,fun _ t => t.1⟩ (by omega)
  obtain ⟨A,B,⟨a,g⟩,⟨b,h⟩,ne⟩ := HubTruss.pair (BlockTools.weaken s.sup.hk u)
  have eq (Y) (j : C Y) (m : sub (rest W X) Y) : W = Y :=
    s.sup.anti W Y p j (fun x t => by
      by_cases r : X x
      · exact (f _ j).1 x r
      exact m x ⟨t,r⟩)
  exact ne ((eq _ a g).symm.trans (eq _ b h))

theorem fresh (r : dense C) (q : triple C a b c) (f : room D C X n) : ¬X a := by
  obtain ⟨W,p,i,j⟩ := r _ _ q.2.1 q.2.2.1
  exact fun t => ban q p ((f _ p).1 _ t) i j

theorem shrink (g : Ground D) (r : dense C) (q : triple C a b c) (f : room D C X (n+2)) :
    room D (pair C b c) (put (put X b) c) n := by
  have eq := FaceTight.sizePair g r q (fresh r (swap q) f) (fresh r (swap (flip q)) f)
  rintro W ⟨p,i,j⟩
  refine ⟨?_,by have := (f _ p).2; omega⟩
  rintro _ ((t|rfl)|rfl)
  · exact (f _ p).1 _ t
  · exact i
  exact j

theorem differ (q : triple C a u v) (i : occurs3 C a b v) : u ≠ b := by
  rintro rfl
  obtain ⟨_,p,r,s,t⟩ := i
  exact ban q p r s t

theorem forced (g : Ground D) (r : dense C) (h : tight C)
    (q : triple C a b c) (p : triple C a u v) (z : cross C a b c u v)
    (f : room D C X (n+4)) :
    room D (pair C b c) (put (put (put (put X b) c) u) v) n := by
  have eq := FaceTight.sizePair g r q (fresh r (swap q) f) (fresh r (swap (flip q)) f)
  have du : ¬put (put X b) c u := fun w => w.elim
    (fun t => t.elim (fresh r (swap p) f) (differ p z.2.1)) (differ p z.2.2.2)
  have dv : ¬put (put X b) c v := fun w => w.elim
    (fun t => t.elim (fresh r (swap (flip p)) f) (differ (flip p) z.1)) (differ (flip p) z.2.2.1)
  have eq' := FaceTight.sizePair g r p du dv
  rintro W ⟨t,i,j⟩
  have m : ¬W a := fun w => ban q t w i j
  refine ⟨?_,by have := (f _ t).2; omega⟩
  rintro _ ((((w|rfl)|rfl)|rfl)|rfl)
  · exact (f _ t).1 _ w
  · exact i
  · exact j
  · exact h _ _ _ p W t m
  exact h _ _ _ (flip p) W t m

theorem charge (o : Ground Ω) (s : Site D C (2*t+3) k)
    (q : triple C a b c) (p : triple C a u v) (z : cross C a b c u v) :
    4*(k*3^t) + num Ω (pair C b c) ≤ num Ω C := by
  have cost (x) (i : occurs3 C a x u) (j : occurs3 C a x v) :
      2*(k*3^t) ≤ num Ω (pair C a x) := by
    have := (base (D:=D) (k:=k) o t).1 _ (three s i)
    have := (base (D:=D) (k:=k) o t).1 _ (three s j)
    have b' : num Ω (cell C a x u)+num Ω (cell C a x v) ≤ num Ω (pair C a x) :=
      Mass.disj Ω (fun _ _ l m => ban p l.1 l.2.1 l.2.2.2 m.2.2.2)
        (fun _ _ l => ⟨l.1,l.2.1,l.2.2.1⟩) (fun _ _ l => ⟨l.1,l.2.1,l.2.2.1⟩)
    omega
  have := cost b z.1 z.2.1
  have := cost c z.2.2.1 z.2.2.2
  have := split Ω q
  omega

theorem extra (o : Ground Ω) (s : Site D C (2*t+1+4) k)
    (q : triple C a b c) (w : C W) (i : ¬W a) (j : ¬W b) :
    3*(k*3^t) ≤ 2*num Ω (fun T => C T ∧ ¬T a ∧ ¬T b) := by
  obtain ⟨x,y,r,l,m⟩ := s.block _ w a q.1 i
  obtain ⟨u,v,f,g,h⟩ := s.block _ w b q.2.1 j
  have t' := two (two s (x:=x) (y:=y) ⟨W,w,r,l⟩) (x:=u) (y:=v) ⟨W,⟨w,r,l⟩,f,g⟩
  apply Nat.le_trans ((base (D:=D) (k:=k) o t).2 _ t') (Nat.mul_le_mul_left _ (Mass.mono Ω ?_))
  rintro T _ ⟨⟨p,e,t⟩,d,z⟩
  exact ⟨p,fun k => ban m p k e t,fun k => ban h p k d z⟩

theorem loose (h : ¬tight C) : ∃ a b c W, triple C a b c ∧ C W ∧ ¬W a ∧ ¬W b := by
  apply Classical.byContradiction
  exact fun n => h (fun a b c i W w j => Classical.byContradiction fun l => n ⟨a,b,c,W,i,w,j,l⟩)
end FaceFork
