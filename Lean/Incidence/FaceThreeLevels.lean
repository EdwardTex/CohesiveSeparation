import FaceBand
import FaceEighteenWidth
import FaceTwentyOne
import FaceSeries

namespace FaceThreeLevels
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceCube (used)
open FaceAnchor (tour)
open Mass (num)
variable {V : Type} {D : List V} {C F : Family V} {X : SetOf V} {G : V → V → Prop} {p : Nat}

/-- For one free object point, nine triples through each point
    would exceed the density allowed on just six points. -/
theorem nine : FaceExact.Lower 3 1 2 9 21 := by
  intro V D E P g h l w c
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨C,s,t⟩ := start (d:=1) (q:=2) g l (by decide : 2 ≤ 9) (certificate.mp c)
  have f : sub C (link P E) := fun _ i => (t _ i).1.1
  apply FaceLink.count.mpr
  apply BlockTools.mono (show sub C _ from fun _ i => (t _ i).1)
  have a := pay Ω s (fun _ i => (many o).mp (FaceFront.rows (shrink s i)))
  have n := vertices (a:=3) s (by decide)
  rw [FaceSpread.sameFree] at n a
  apply (many o).mpr
  have v := FaceEighteenWidth.density g o (down h) l w f (FaceSpread.rows s)
  by_cases m : 7 ≤ num D (used C)
  · omega
  rw [show num D (used C)=6 by omega] at v
  simp [bin] at v
  omega

theorem all {w : Nat} : FaceExact.Lower w 0 3 21 21 := by
  intro V D E P g h l w c
  obtain ⟨C,s,t⟩ := start (d:=0) (q:=3) g l (by decide : 2 ≤ 21) (certificate.mp c)
  exact FaceLink.count.mpr (BlockTools.mono (fun _ i => (t _ i).1) (FaceFront.rows s))

theorem profile : FaceBlocks.Build 3 3 21 (fun i => FacePaley.cost (3-i)) :=
  ⟨_,_,_,by decide,FacePaley.shape⟩

theorem uniform (l : 3 ≤ p) :
    FaceExact.Exact p 3 2 1 3 18 ∧ FaceExact.Exact p 3 1 2 9 21 ∧
    FaceExact.Exact p 3 0 3 21 21 :=
  ⟨FaceEighteenWidth.exactThree l,
    ⟨nine,FaceBuild.realize profile (by decide) l (by decide)⟩,
    ⟨all,FaceBuild.realize profile (by decide) l (by decide)⟩⟩

theorem ordinary (l : 2 ≤ p) :
    FaceExact.Exact p 2 2 1 3 27 ∧ FaceExact.Exact p 2 1 2 9 27 ∧
    FaceExact.Exact p 2 0 3 21 21 := by
  refine ⟨FaceBand.power (b:=2) (by decide) l 2 0,
    FaceBand.power (b:=2) (by decide) l 1 1,all,?_⟩
  let f := fun j : Nat => if j=0 then 21 else 0
  have t : FaceBlocks.Build 2 3 21 f := by
    apply FaceBlocks.combine (FaceLayers.one (b:=1) (i:=1) 20 (by decide))
      (FaceLayers.build 0 (b:=1) (by decide) 2)
    intro i j _ _
    by_cases v : i+j=0
    · rw [show i=0 by omega,show j=0 by omega]
      unfold f; decide
    simp [f,v]
  exact FaceBuild.realize t (by decide) l (by unfold f; decide)

theorem promotion (g : Ground D) (asym : ∀ a b, G a b → ¬G b a)
    (cap : limit D 3 (link (tour G) X))
    (c : gain (tour G) D X (num D X+2) (num D X+3) 3 ∨
         gain (tour G) D X (num D X+1) (num D X+3) 9 ∨
         gain (tour G) D X (num D X+0) (num D X+3) 21) :
    Many 21 (birth (tour G) X) := by
  have w := FaceLink.width (E:=X) g (FaceAnchor.down (G:=G)) (FaceTriple.width g) (by decide)
  rcases c with i|i|i
  · exact FaceTwentyOne.promotion g asym cap i
  · exact FaceExact.gain nine g FaceAnchor.down cap w i
  exact FaceExact.gain all g FaceAnchor.down cap w i

open FacePaley in
theorem common : limit FacePaley.D 3 (tour FacePaley.G) ∧
    cert FacePaley.D 2 3 3 (tour FacePaley.G) ∧ cert FacePaley.D 1 3 9 (tour FacePaley.G) ∧
    cert FacePaley.D 0 3 21 (tour FacePaley.G) ∧ ¬Many 22 (maximal (tour FacePaley.G)) := by
  refine ⟨FacePaley.certificate.1,FacePaley.certificate.2.1,?_,?_,FacePaley.certificate.2.2⟩
  all_goals rw [FacePaley.family]; exact FaceBlocks.support FacePaley.shape (by decide)

end FaceThreeLevels
