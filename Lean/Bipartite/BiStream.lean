import BiTwo
import UniformChange

/- Reduce the support-two change bit to capped pair intersections.
   No previous decomposition is needed, even after a positive answer. -/
namespace BiStream
open BiBoundary BiLoss Cone BlockTools ButterflyBlock
open TimeWire.Stream (two other)
variable {R C : Type} {G : Mat R C} {x : R} {y : C}

def common (G : Mat R C) (a b : R) (j : C) := G a j ∧ G b j

def protectedEnd (G : Mat R C) (x : R) :=
  Many 3 (G x) ∨ ∃ j k, G x j ∧ G x k ∧ j ≠ k ∧ Many 3 (common (BiLoss.flip G) j k)

theorem three {V : Type} {P : V → Prop} {a b c : V}
    (u : P a) (v : P b) (w : P c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Many 3 P := by
  have t : Many 2 (fun i => P i ∧ i ≠ a) := two ⟨v,ab.symm⟩ ⟨w,ac.symm⟩ bc
  exact mono (fun _ p => p.elim (fun e => e.symm ▸ u) And.left)
    (addOne a t (fun h => h.2 rfl))

theorem localTest (s : spare G x y) : protectedEnd G x ↔ enough G x := by
  constructor
  · rintro (h|⟨j,k,b,d,ne,h⟩)
    · obtain ⟨z,n,_,a⟩ := s
      obtain ⟨f,p,i⟩ := h
      have t := UniformChange.remove (r:=2) (show Many 3 (G x) from ⟨f,p,i⟩) (f 0)
      exact ⟨_,p 0,push (fun v => (z,v)) (by simp)
        (fun v u => ⟨n.symm,u.2.symm,u.1,a _ (p 0),a _ u.1⟩) t⟩
    · have t := UniformChange.remove (r:=2) h x
      exact ⟨j,b,push (fun i => (i,k)) (by simp)
        (fun i u => ⟨u.2.symm,ne,d,u.1.1,u.1.2⟩) t⟩
  · rintro ⟨j,h,f,p,i⟩
    have a := p 0
    have b := p 1
    by_cases e : (f 0).2 = (f 1).2
    · right
      refine ⟨j,(f 0).2,h,a.2.2.1,a.2.1,three (a:=x) (b:=(f 0).1) (c:=(f 1).1)
        ⟨h,a.2.2.1⟩ ⟨a.2.2.2.1,a.2.2.2.2⟩ ⟨b.2.2.2.1,?_⟩ a.1 b.1 ?_⟩
      · exact e.symm ▸ b.2.2.2.2
      · exact fun v => (by decide : (0:Fin 2) ≠ 1) (i _ _ (Prod.ext v e))
    · exact .inl (three h a.2.2.1 b.2.2.1 a.2.1 b.2.1 e)

/- Equivalent to summing the clipped row intersection counts over
   neighbors of y, then testing whether the sum reaches two. -/
def sumTwo (G : Mat R C) (x : R) (y : C) :=
  (∃ a, G a y ∧ Many 2 (common G x a)) ∨
  Many 2 (fun a => G a y ∧ ∃ c, common G x a c)

theorem sumCross : sumTwo G x y ↔ Many 2 (cross G x y) := by
  constructor
  · rintro (⟨a,h,w⟩|⟨f,p,i⟩)
    · exact push (fun c => (a,c)) (by simp) (fun c u => ⟨h,u⟩) w
    · obtain ⟨u,a⟩ := (p 0).2
      obtain ⟨v,b⟩ := (p 1).2
      exact two (e:=(f 0,u)) (f:=(f 1,v)) ⟨(p 0).1,a⟩ ⟨(p 1).1,b⟩
        (fun g => (by decide : (0:Fin 2) ≠ 1) (i _ _ (congrArg Prod.fst g)))
  · rintro ⟨f,p,i⟩
    have a := p 0
    have b := p 1
    by_cases e : (f 0).1 = (f 1).1
    · exact .inl ⟨_,a.1,two (e:=(f 0).2) (f:=(f 1).2) a.2
        ⟨b.2.1,e.symm ▸ b.2.2⟩
        (fun g => (by decide : (0:Fin 2) ≠ 1) (i _ _ (Prod.ext e g)))⟩
    · exact .inr (two ⟨a.1,_,a.2⟩ ⟨b.1,_,b.2⟩ e)

theorem change (m : ¬G x y) (h : few (add G x y) x y) (l : intact G x y) :
    gain G x y 2 ↔
    (¬protectedEnd (BiLoss.flip G) y ∧ sumTwo G x y) ∨
    (¬protectedEnd G x ∧ sumTwo (BiLoss.flip G) y x) := by
  obtain ⟨s,t⟩ := (backups m).mp l
  have rev : Many 2 (cross (BiLoss.flip G) y x) ↔ Many 2 (cross G x y) := by
    constructor <;> apply push Prod.swap (fun _ _ e => congrArg Prod.swap e) <;>
      exact fun _ p => ⟨p.2.1,p.1,p.2.2⟩
  rw [threeBirths m h l,localTest s,localTest t,sumCross,sumCross,rev]
  grind

theorem shortSide (a : ¬protectedEnd G x) : ¬ Many 3 (G x) := fun m => a (.inl m)
end BiStream
