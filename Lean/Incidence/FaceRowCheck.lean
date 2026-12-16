import FaceBinomial

namespace FaceRowCheck
open DeltaFamily FaceCount FaceProduct FaceBranch FaceBlocks Cone
open Mass (num)
variable {n b d m w k p : Nat}

def profile (m : Nat) (f : Nat → Nat) (h : Fin b → Fin n → Bool) :=
  let D := List.finRange n
  let I := List.finRange b
  (I.all fun i => decide ((D.filter (h i)).length=m) &&
     I.all fun j => i==j || D.any fun x => h i x != h j x) &&
  (FaceCycles.subsets D).all fun L =>
    decide (f L.length ≤ 1) || decide (f L.length ≤ (I.filter fun i => L.all (h i)).length)

def valid (d m k : Nat) (h : Fin b → Fin n → Bool) :=
  let D := List.finRange n
  let I := List.finRange b
  (I.all fun i => decide ((D.filter (h i)).length=m) &&
     I.all fun j => i==j || D.any fun x => h i x != h j x) &&
  (FaceCycles.subsets D).all fun L => L.length != d ||
    decide (k ≤ (I.filter fun i => L.all (h i)).length)

theorem single (h : Fin b → Fin n → Bool) (v : valid d m k h=true) :
    profile m (fun j => if j=d then k else 0) h=true := by
  obtain ⟨a,t⟩ := (Bool.and_eq_true _ _).mp v
  refine (Bool.and_eq_true _ _).mpr ⟨a,List.all_eq_true.mpr ?_⟩
  intro L l
  have z := List.all_eq_true.mp t _ l
  by_cases p : L.length=d
  · simpa [p] using (show (k ≤ 1 ∨ k ≤ ((List.finRange b).filter (fun i => L.all (h i))).length)
      from .inr (by simpa [p] using z))
  simp [p]

theorem shape {f : Nat → Nat} (h : Fin b → Fin n → Bool) (hb : 0 < b)
    (v : profile m f h=true)
    (width : bounded (List.finRange n) w (faces ((List.finRange b).map (fun i x => h i x=true)))) :
    Shape (List.finRange n) ((List.finRange b).map (fun i x => h i x=true)) w m f := by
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
  refine ⟨g,⟨_,List.mem_map.mpr ⟨⟨0,hb⟩,a.all _,rfl⟩⟩,len,width,?_⟩
  intro X hx
  by_cases t : f (num D X) ≤ 1
  · obtain ⟨T,u⟩ := hx
    exact BlockTools.weaken t ⟨fun _ => T,fun _ => u,fun a b _ => Fin.ext (by omega)⟩
  let hit := fun i => (MoonBound.inside D X).all (h i)
  have z := List.all_eq_true.mp c _ (FaceCycles.subset D X)
  have cnt : f (num D X) ≤ (I.filter hit).length := by
    exact of_decide_eq_true (((Bool.or_eq_true _ _).mp z).resolve_left (fun p => t (of_decide_eq_true p)))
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
  refine ⟨_,D,R,by simp [R,I],shape h hb (single h v) ?_⟩
  · intro Y bad
    change ∃ Z, num D Z ≤ w ∧ sub Z Y ∧ ¬faces R Z
    by_cases l : num D Y ≤ w
    · exact ⟨Y,l,reflSub _,bad⟩
    obtain ⟨Z,_,subZ,sz⟩ := fill g (A:=nil _) (B:=Y) (r:=m+1) (fun _ i => i.elim)
      (by rw [zero]; omega) (by omega)
    refine ⟨Z,by omega,subZ,?_⟩
    rintro ⟨T,j,u⟩
    have := len T j
    have := Mass.mono D (fun x _ => u x)
    omega
end FaceRowCheck
