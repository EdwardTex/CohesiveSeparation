import FaceReveal
namespace FaceOrder
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceSwaps FaceReturns
open FaceAnchor (tour)
variable {G : V → V → Prop} {A B : SetOf V} {z : V}
open FaceDouble FaceSlot
open FaceReveal (other)

def side (D : List V) (G : V → V → Prop) (A W : SetOf V) :=
  ∃ x, W x ∧ ¬A x ∧ num D (before G A x)%2=0

theorem restore (i : W x) : put (drop W x) x=W := by
  refine antisym (fun _ t => t.elim And.left (fun e => e.symm ▸ i)) ?_
  intro y t
  by_cases v : y=x
  · exact .inr v
  exact .inl ⟨t,v⟩

theorem sideIff (D : List V) (G : V → V → Prop) (i : ¬A x) :
    side D G A (put A x) ↔ num D (before G A x)%2=0 := by
  refine ⟨?_,fun j => ⟨x,.inr rfl,i,j⟩⟩
  rintro ⟨y,q,t,h⟩
  rw [←q.resolve_left t]; exact h

theorem opposite (s : Site D Ω C G m k) (j : both Ω C X x W T) :
    ¬(side D G (drop W x) T ↔ side D G (drop W x) W) := by
  obtain ⟨U,u,n⟩ := other s j
  obtain ⟨y,t,l,_⟩ := shape s.g s.len j.1
  obtain ⟨z,v,q,e⟩ := shape s.g s.len u.2
  have i := j.1.2.1
  have r := j.1.2.2.2.2
  have wt := j.1.2.2.1
  have wx := j.1.1
  have xy : x ≠ y := fun a => l (a ▸ i)
  have w : put (drop W x) y=T := by
    apply FaceBranch.same s.g (fun _ p => p.elim (r _) (fun g => g.symm ▸ t))
    rw [plus s.g _ (fun h => l h.1),FaceRows.minus s.g i,s.len _ wt,s.len _ wx]
  have zy : z ≠ y := by
    rintro rfl
    have f : sub W U := by
      intro b p
      by_cases g : b=x
      · exact g.symm ▸ u.1.2.1
      rw [←e]
      exact .inl ⟨r _ ⟨p,g⟩,fun a => l (a ▸ p)⟩
    exact n (FaceBranch.same s.g f (by rw [s.len _ wx,s.len _ u.1.1.1]))
  have a : ¬drop W x x := fun p => p.2 rfl
  have b : ¬drop W x y := fun p => l p.1
  have d : tour G (put (put (drop (drop W x) z) x) y) := by
    apply FaceAnchor.down _ U _ (s.ok U u.1.1.1).1
    rw [← e]
    rintro _ ((p|rfl)|rfl)
    · exact .inl ⟨r _ p.1,p.2⟩
    · exact .inr rfl
    exact .inl ⟨t,Ne.symm zy⟩
  have p := parity s.g s.asym (by rw [restore i]; exact (s.ok _ wx).1)
    (by rw [w]; exact (s.ok _ wt).1) xy a b
    (by rw [restore i]; exact fun h => l ((s.ok _ wx).2 _ h (fun _ v => .inl v) _ (.inr rfl))) d
  have m := sideIff D G a
  have m' := sideIff D G b
  rw [restore i] at m
  rw [w] at m'
  rw [m,m']; omega

def group (D : List V) (G : V → V → Prop) (C : Family V) (A W : SetOf V) :=
  fun T => rows C A T ∧ (side D G A T ↔ side D G A W)

theorem localScore (s : Site D Ω C G m k) (X : SetOf V) (x : V) (W : SetOf V) :
    h Ω C x W + num Ω (group D G C (drop W x) W) ≤ score Ω C X x W := by
  have l : num Ω (both Ω C X x W) + num Ω (group D G C (drop W x) W) ≤ h Ω C x W :=
    Mass.disj Ω (fun _ _ i j => opposite s i j.2)
      (fun _ _ j => ⟨j.1.2.2.1,j.1.2.2.2.2⟩) (fun _ _ t => t.1)
  unfold score
  omega
end FaceOrder
