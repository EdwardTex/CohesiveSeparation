import FaceExact
import FaceLocal

namespace FaceSeven
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceAnchor Cone
open Mass (num)

abbrev V := Fin 7
def D := List.finRange 7
def table : List (List Nat) :=
  [[1,2],[3,5,6],[1,3,5,6],[0,4,6],[0,1,2],[0,3,4],[0,4,5]]
def facets : List (List Nat) :=
  [[1,2,5,6],[1,2,3,6],[1,2,3,5],[0,4,5,6],[0,1,2,4],[0,3,4,6],[0,3,4,5]]

def arc (x y : V) := (table[x.val]?.getD []).contains y.val
def G (x y : V) := arc x y=true
def inside (i x : V) := (facets[i.val]?.getD []).contains x.val
def row (i : V) : SetOf V := fun x => inside i x=true
def R := D.map row

def ordered (L : List V) := L.all fun x => L.all fun y => L.all fun z =>
  !(arc x y && arc y z) || arc x z

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem asymmetric : ∀ x y, G x y → ¬G y x := by
  unfold G
  decide +kernel

theorem tournament : ∀ x y, x ≠ y → G x y ∨ G y x := by
  unfold G
  decide +kernel

theorem check : (FaceCycles.subsets D).all (fun L =>
    ordered L == D.any fun i => L.all (inside i)) = true := by decide +kernel

theorem cover {U I : Type} {D : List U} {L : List I}
    {arc : U → U → Bool} {inside : I → U → Bool}
    (g : ∀ x : U, x ∈ D)
    (tournament : ∀ x y, x ≠ y → arc x y=true ∨ arc y x=true)
    (check : (FaceCycles.subsets D).all (fun T =>
      (T.all fun x => T.all fun y => T.all fun z =>
        !(arc x y && arc y z) || arc x z) == L.any fun i => T.all (inside i)) = true) :
    tour (fun x y => arc x y=true) =
      FaceBlocks.faces (L.map (fun i x => inside i x=true)) := by
  funext X
  have h := List.all_eq_true.mp check _ (FaceCycles.subset D X)
  simp only [beq_iff_eq] at h
  apply propext
  constructor
  · intro u
    have j : (MoonBound.inside D X).all (fun x => (MoonBound.inside D X).all (fun y =>
        (MoonBound.inside D X).all fun z => !(arc x y && arc y z) || arc x z))=true := by
      simp only [List.all_eq_true,Mass.mem,g,true_and]
      intro x a y c z l
      by_cases i : arc x y=true
      · by_cases e : arc y z=true
        · exact Bool.or_eq_true _ _ |>.mpr (.inr (u.2 x y z a c l i e))
        simp at e
        simp [e]
      simp at i
      simp [i]
    rw [h] at j
    obtain ⟨i,t,p⟩ := List.any_eq_true.mp j
    exact ⟨_,List.mem_map.mpr ⟨i,t,rfl⟩,fun _ a => List.all_eq_true.mp p _ (Mass.mem.mpr ⟨g _,a⟩)⟩
  rintro ⟨T,t,u⟩
  obtain ⟨i,j,rfl⟩ := List.mem_map.mp t
  have e : (L.any fun i => (MoonBound.inside D X).all (inside i))=true :=
    List.any_eq_true.mpr ⟨i,j,List.all_eq_true.mpr (fun _ l => u _ (Mass.mem.mp l).2)⟩
  rw [← h] at e
  simp only [List.all_eq_true,Mass.mem,g,true_and] at e
  refine ⟨fun _ _ _ _ => tournament _ _,?_⟩
  intro x y z a c l xy yz
  simpa [xy,yz] using e x a y c z l

theorem family : tour G = FaceBlocks.faces R :=
  cover (D:=D) (L:=D) (inside:=inside) (arc:=arc) CoreTruss.memFin tournament check

theorem shape : FaceBlocks.Shape D R 3 4 (fun i => if i=1 then 4 else 0) := by
  have g : Ground D := FaceBlocks.ground _
  have good : ∀ i : V, (D.filter (inside i)).length=4 := by decide +kernel
  have through : ∀ x : V, (D.filter fun i => inside i x).length=4 := by decide +kernel
  have unique : ∀ i j : Fin 7, i=j ∨ (D.any fun x => inside i x != inside j x)=true := by decide +kernel
  refine ⟨g,⟨_,List.mem_map.mpr ⟨0,g.all _,rfl⟩⟩,?_,by rw [← family]; exact FaceTriple.width g,?_⟩
  · intro T t
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact (FaceCycles.count D (inside i)).trans (good i)
  intro X _
  split
  next h =>
    obtain ⟨x,i,_⟩ := gap (A:=FaceBlocks.nil V) (B:=X) (D:=D) (by rw [FaceBlocks.zero,h]; omega)
    have a : sub (put (FaceBlocks.nil V) x) X := fun _ j => j.elim False.elim (fun e => e.symm ▸ i)
    have eq := same g a (by rw [FaceCount.plus g _ (by exact fun e => e),FaceBlocks.zero,h])
    have m := enumerate g (fun j => inside j x=true)
    rw [FaceCycles.count,through] at m
    apply mapMany (fun j T => row j=T) _ _ m
    · intro j t
      refine ⟨_,⟨List.mem_map.mpr ⟨j,g.all _,rfl⟩,?_⟩,rfl⟩
      rw [← eq]
      exact fun _ b => b.elim False.elim (fun e => e.symm ▸ (show row j x from t))
    intro j k T s t
    rcases unique j k with l|h
    · exact l
    obtain ⟨y,_,n⟩ := List.any_eq_true.mp h
    have z := congrFun (s.trans t.symm) y
    unfold row at z
    cases r : inside j y <;> cases v : inside k y <;> simp [r,v] at n z
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem exampleLink : limit D 4 (tour G) ∧ cert D 1 4 4 (tour G) ∧ ¬Many 8 (maximal (tour G)) := by
  rw [family]
  refine ⟨FaceBlocks.capSize shape, FaceBlocks.support shape (by decide),?_⟩
  intro h
  have t := BlockTools.bound (xs:=R) h (fun _ j => FaceBlocks.maximalRows j)
  simp [R,D] at t

variable {W : Type} {L : List W} {E : SetOf W} {H : W → W → Prop} {P : Family W} {q : Nat}

theorem directed (g : Ground L) (a : num L E=2)
    (l : limit L (3+q) (tour H)) (c : gain (tour H) L E 3 (3+q) 4) :
    Many 7 (birth (tour H) E) := by
  have t : FaceExact.Lower 3 1 q 4 7 := by
    have h : FaceExact.Lower 3 1 q 4
        (if FaceExact.cost 6 ≤ 3 ∧ 1+4-2 ≤ q then 6 else 7) :=
      FaceExact.sharp (by decide) (by decide) (by decide) (by decide) q
    rw [if_neg (fun r => (by decide : ¬ FaceExact.cost 6 ≤ 3) r.1)] at h
    exact @h
  have eq : num L E+(1+q)=3+q := by omega
  apply FaceExact.gain t g FaceAnchor.down (linkLimit (by rwa [eq]))
    (FaceLink.width g FaceAnchor.down (FaceTriple.width g) (by decide))
  rwa [eq,a]

theorem binary (g : Ground L) (her : hereditary P) (fl : PartRigid.localFlag P E)
    (a : num L E=2) (l : limit L (3+q) P) (c : gain P L E 3 (3+q) 4) :
    Many 8 (birth P E) := by
  have h := FaceLocal.anchored g her fl (cap g l) (by omega) (by decide : 2 ≤ 4)
    (by decide : 2^1 < 4) (by omega) (extract her c)
  rw [a] at h
  exact h
end FaceSeven
