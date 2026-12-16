import FaceRowCheck
import FaceSeven
import Cohesive

namespace FacePaley
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBlocks FaceAnchor Cone
open Mass (num)

/-- Size of the product, also the guaranteed number of completions
    when n positions remain free. -/
def cost (n : Nat) := 21^(n/3)*3^(n%3)

abbrev V := Fin 7
def D := List.finRange 7
def I := List.finRange 21
def G (x y : V) := Cohesive.arc x y=true
def triples : List (List Nat) :=
  [[0,1,2],[0,1,4],[0,1,6],[0,2,4],[0,2,5],[0,3,4],[0,3,5],
   [0,3,6],[0,5,6],[1,2,3],[1,2,5],[1,3,5],[1,3,6],[1,4,5],
   [1,4,6],[2,3,4],[2,3,6],[2,4,6],[2,5,6],[3,4,5],[4,5,6]]
def hit (i : Fin 21) (x : V) := (triples[i.val]?.getD []).contains x.val
def R := I.map (fun i x => hit i x=true)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem asym : ∀ x y, G x y → ¬G y x := by
  intro x y p
  have t := (Cohesive.template x y p).1
  simp [G,t]

theorem family : tour G=faces R :=
  FaceSeven.cover (D:=D) (L:=I) (inside:=hit) (arc:=Cohesive.arc) CoreTruss.memFin
    Cohesive.tournament (by decide +kernel)

theorem shape : Shape D R 3 3 (fun i => cost (3-i)) := by
  apply FaceRowCheck.shape hit (by decide) (by decide +kernel)
  change bounded D 3 (faces R)
  rw [←family]
  exact FaceTriple.width (ground _)

theorem certificate : limit D 3 (tour G) ∧ cert D 2 3 3 (tour G) ∧ ¬Many 22 (maximal (tour G)) := by
  rw [family]
  refine ⟨capSize shape,support shape (by decide),?_⟩
  intro h
  have t := BlockTools.bound (xs:=R) h (fun _ j => maximalRows j)
  simp [R,I] at t
end FacePaley
