import FaceBinomial

namespace FaceRowCheck
open DeltaFamily FaceCount FaceProduct FaceBranch FaceBlocks Cone
open Mass (num)
variable {n b d m w k p : Nat}

def valid (d m k : Nat) (h : Fin b → Fin n → Bool) :=
  let D := List.finRange n
  let I := List.finRange b
  (I.all fun i => decide ((D.filter (h i)).length=m) &&
     I.all fun j => i==j || D.any fun x => h i x != h j x) &&
  (FaceCycles.subsets D).all fun L => L.length != d ||
    decide (k ≤ (I.filter fun i => L.all (h i)).length)

/-- Certify a physical upper bound from an incidence table with a support
    guarantee on all d-sets. No density requirement on the support. -/
theorem upper (h : Fin b → Fin n → Bool) (hb : 0 < b) (hw : m+1 ≤ w) (le : w ≤ p)
    (v : valid d m k h=true) : FaceBuild.Realized p w d m k b := by
  let D := List.finRange n
  let I := List.finRange b
  let row (i : Fin b) : SetOf (Fin n) := fun x => h i x=true
  let R := I.map row
  have g : Ground D := ground _
  have a : Ground I := ground _
  obtain ⟨s,c⟩ := (Bool.and_eq_true _ _).mp v
  have check (i : Fin b) := List.all_eq_true.mp s i (a.all i)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  have len : ∀ T, T ∈ R → num D T=m := by
    intro T t
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact (FaceCycles.count D (h i)).trans (check i).1
  apply FaceBuild.realize (f:=fun j => if j=d then k else 0) _ (by omega) le (by simp)
  refine ⟨_,D,R,by simp [R,I],g,⟨_,List.mem_map.mpr ⟨⟨0,hb⟩,a.all _,rfl⟩⟩,len,?_,?_⟩
  · intro Y bad
    by_cases l : num D Y ≤ w
    · exact ⟨Y,l,reflSub _,bad⟩
    obtain ⟨Z,_,subZ,sz⟩ := fill g (A:=nil _) (B:=Y) (r:=m+1) (fun _ i => i.elim)
      (by rw [zero]; omega) (by omega)
    refine ⟨Z,by omega,subZ,?_⟩
    rintro ⟨T,j,u⟩
    have := len T j
    have := Mass.mono D (fun x _ => u x)
    omega
  intro X _
  split
  next size =>
    let hit := fun i => (MoonBound.inside D X).all (h i)
    have z := List.all_eq_true.mp c _ (FaceCycles.subset D X)
    change (MoonBound.inside D X).length=d at size
    have cnt : k ≤ (I.filter hit).length := by
      simpa [I,hit,size] using z
    have avail := enumerate a (fun i => hit i=true)
    rw [FaceCycles.count] at avail
    apply BlockTools.weaken cnt
    apply mapMany (fun i T => row i=T) _ _ avail
    · intro i t
      refine ⟨_,⟨List.mem_map.mpr ⟨i,a.all _,rfl⟩,?_⟩,rfl⟩
      exact fun x y => List.all_eq_true.mp t x (Mass.mem.mpr ⟨g.all _,y⟩)
    intro i j T r t
    have e := List.all_eq_true.mp (check i).2 j (a.all j)
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne] at e
    rcases e with l|⟨x,_,ne⟩
    · exact l
    have u := congrFun (r.trans t.symm) x
    unfold row at u
    cases f : h i x <;> cases y : h j x <;> simp [f,y] at ne u
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
end FaceRowCheck
