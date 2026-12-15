import FaceTouch

namespace FaceResidue
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict FaceSelect Cone
open FaceFacetGrowth (sectionRows)
open FaceCube (compat used)
open FaceTouch (Groups)
open Mass (num)
variable {I V : Type} {L : List I} {D : List V} {Ω : List (SetOf V)}
  {C P : Family V} {W : SetOf V} {A : I → SetOf V} {d q k b : Nat}

def pool (A : I → SetOf V) : SetOf V := fun x => ∃ i, A i x

theorem mass (l : Ground L) (u : Groups D P C A b) :
    L.length*(b+1) ≤ num D (pool A) := by
  have h := rectangle L D (FaceBlocks.full I) (pool A) A (m:=b+1) (n:=1)
    (fun i _ => Nat.le_trans (Nat.le_of_eq (u.sz i).symm)
      (Mass.mono D (fun x _ v => ⟨⟨i,v⟩,v⟩))) (fun x t => by
        obtain ⟨i,v⟩ := t
        exact Mass.solo l.nd (x:=i) (fun _ _ a => u.dis _ _ _ a.2 v))
  rwa [FaceBlocks.allSize,Nat.mul_one] at h

/-- Pin the points selected by one active row in a maximal disjoint collection
    of groups. Every remaining point is outside their union. -/
theorem residue (l : Ground L) (o : Ground Ω) (u : Groups D P C A b)
    (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (s : Node D C (FaceBlocks.nil V) d q k) (lo : b^q < k)
    (lim : limit D (d+q) P) (hb : 0 < b) (t : L.length ≤ d)
    (live : sub (pool A) (used C)) (maxi : FaceScarce.scarce D P (rest (used C) (pool A)) b) :
    (d+q)*(b+2) ≤ num D (used C)+3*(q*b)+L.length := by
  have g := s.sup.g
  obtain ⟨W,w⟩ := s.sup.ne
  let X := fun x => W x ∧ pool A x
  have z := FaceTouch.freeSize l g u w (ok _ w).1 (FaceBlocks.full _)
  have nx : num D X=L.length := by simpa [FaceBlocks.full,pool,X,FaceBlocks.allSize] using z
  have r := FaceFacetGrowth.restrictRows s w (X:=X) (fun _ p => p.1)
    (show num D X+(d-L.length)=d by omega)
  have f : sub (free (sectionRows C X) X) (rest (used C) (pool A)) := by
    rintro x ⟨⟨T,⟨p,v⟩,j⟩,e⟩
    refine ⟨⟨_,p,j⟩,?_⟩
    rintro ⟨i,h⟩
    obtain ⟨y,a,m⟩ := u.hits W w i
    have iX : X y := ⟨a,i,m⟩
    exact e ((u.excl i x y h m ⟨_,(ok _ p).1,j,v _ iX⟩).symm ▸ iX)
  have small := FaceScarce.size hb o cl (fun T m => ok T m.1) r lo
    (by rw [show num D X+(d-L.length+q)=d+q by omega]; exact lim)
    (fun _ i => maxi _ (comp i f))
  have v := Mass.mono D (fun x _ => f x)
  have h := splitSize D live
  have bnd := mass l u
  have e := Nat.add_mul (d-L.length+q) L.length (b+2)
  rw [show d-L.length+q+L.length=d+q by omega,Nat.mul_succ L.length] at e
  omega
end FaceResidue
