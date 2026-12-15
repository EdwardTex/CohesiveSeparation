import FaceRowCheck

namespace FaceOmissions
open FaceRowCheck
variable {p w : Nat}

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def rows4 : List (List Nat) :=
  [[0,1,2,3],[0,1,3,4],[0,1,3,5],[0,1,4,5],[0,2,3,4],
   [0,2,3,5],[0,2,4,5],[0,3,4,5],[1,2,3,4],[1,2,3,5],
   [1,2,4,5]]

def hit4 (i : Fin 11) (x : Fin 6) := (rows4[i.val]?.getD []).contains x.val

theorem check4 : valid 2 4 4 hit4=true := by decide +kernel

theorem exact4 (hw : 5 ≤ w) (le : w ≤ p) : FaceExact.Exact p w 2 2 4 11 := by
  have l : FaceExact.Lower w 2 2 4 (FaceFront.budget 2 2 4 2) :=
    FaceBinomial.lower (q:=2) (a:=2) (k:=4) (by decide) (by decide) w 2
  rw [show FaceFront.budget 2 2 4 2=11 by decide] at l
  exact ⟨l,upper hit4 (by decide) hw le check4⟩

def rows7 : List (List Nat) :=
  [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,1,3,6],
   [0,1,4,5],[0,1,5,6],[0,2,3,4],[0,2,3,6],[0,2,4,6],
   [0,2,5,6],[0,3,4,5],[0,3,5,6],[0,4,5,6],[1,2,3,4],
   [1,2,3,5],[1,2,4,6],[1,2,5,6],[1,3,4,6],[1,3,5,6],
   [1,4,5,6],[2,3,4,5],[2,3,5,6],[2,4,5,6],[3,4,5,6]]

def hit7 (i : Fin 25) (x : Fin 7) := (rows7[i.val]?.getD []).contains x.val

theorem check7 : valid 2 4 7 hit7=true := by decide +kernel

theorem exact7 (hw : 5 ≤ w) (le : w ≤ p) : FaceExact.Exact p w 2 2 7 25 := by
  have l : FaceExact.Lower w 2 2 7 (FaceFront.budget 3 2 7 2) :=
    FaceBinomial.lower (q:=2) (a:=3) (k:=7) (by decide) (by decide) w 2
  rw [show FaceFront.budget 3 2 7 2=25 by decide] at l
  exact ⟨l,upper hit7 (by decide) hw le check7⟩

def rows8 : List (List Nat) :=
  [[0,1,2,3],[0,1,2,4],[0,1,2,6],[0,1,3,4],[0,1,3,5],
   [0,1,3,6],[0,1,4,5],[0,1,5,6],[0,2,3,5],[0,2,3,6],
   [0,2,4,5],[0,2,4,6],[0,2,5,6],[0,3,4,5],[0,3,4,6],
   [0,4,5,6],[1,2,3,4],[1,2,3,5],[1,2,4,5],[1,2,4,6],
   [1,2,5,6],[1,3,4,6],[1,3,5,6],[1,4,5,6],[2,3,4,5],
   [2,3,4,6],[2,3,5,6],[3,4,5,6]]

def hit8 (i : Fin 28) (x : Fin 7) := (rows8[i.val]?.getD []).contains x.val

theorem check8 : valid 2 4 8 hit8=true := by decide +kernel

theorem exact8 (hw : 5 ≤ w) (le : w ≤ p) : FaceExact.Exact p w 2 2 8 28 := by
  have l : FaceExact.Lower w 2 2 8 (FaceFront.budget 3 2 8 2) :=
    FaceBinomial.lower (q:=2) (a:=3) (k:=8) (by decide) (by decide) w 2
  rw [show FaceFront.budget 3 2 8 2=28 by decide] at l
  exact ⟨l,upper hit8 (by decide) hw le check8⟩

end FaceOmissions
