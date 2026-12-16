import FaceFront

namespace FaceComplete
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceBlocks (Build Shape faces full allSize)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {F : Family V} {U X : SetOf V}
  {p w m d q a j k : Nat}

theorem extensions (g : Ground D) (i : sub X U) (r : num D X=d) :
    UniformChange.size (bin (num D U-d) q)
      (fun W => layer D U (d+q) W ∧ sub X W) := by
  have t := count g (rest U X) q
  have e : num D U-d=num D (rest U X) := by have := splitSize D i; omega
  rw [e]
  constructor
  · apply mapMany (fun Y W => layer D (rest U X) q Y ∧ union X Y=W) _ _ t.1
    · rintro Y ⟨v,z⟩
      have b : away X Y := fun _ l => (v _ l).2
      exact ⟨_,⟨⟨fun x p => p.elim (i x) (fun f => (v _ f).1), by rw [size b,r,z]⟩,
        fun _ l => .inl l⟩,⟨v,z⟩,rfl⟩
    rintro Y T W ⟨h,rfl⟩ ⟨l,u⟩
    have v : away X Y := fun _ t => (h.1 _ t).2
    have w : away X T := fun _ t => (l.1 _ t).2
    exact (strip v).symm.trans ((congrArg (fun Z => rest Z X) u.symm).trans (strip w))
  intro big
  apply t.2
  apply mapMany (fun W Y => sub X W ∧ rest W X=Y) _ _ big
  · rintro W ⟨⟨h,n⟩,v⟩
    have := splitSize D v
    exact ⟨_,⟨fun _ j => ⟨h _ j.1,j.2⟩,by omega⟩,v,rfl⟩
  rintro A B _ ⟨h,rfl⟩ ⟨v,z⟩
  rw [← attach v,z,attach h]

theorem allRanks (g : Ground D) (le : m ≤ num D U) (hw : m+1 ≤ w)
    (h : U=full V) :
    Build w m (bin (num D U) m) (fun i => bin (num D U-i) (m-i)) := by
  subst U
  obtain ⟨_,L,l,u⟩ := FaceSlice.take g (full V) m
  let R := MoonBound.inside L (layer D (full V) m)
  have mem (T) : T ∈ R ↔ layer D (full V) m T :=
    ⟨fun t => (Mass.mem.mp t).2,fun t => Mass.mem.mpr ⟨u _ t,t⟩⟩
  have fits (X) : faces R X ↔ num D X ≤ m := by
    constructor
    · rintro ⟨T,j,b⟩
      rw [← ((mem T).mp j).2]
      exact Mass.mono D (fun _ _ => b _)
    intro x
    obtain ⟨Y,i,b,n⟩ := fill g (fun _ _ => trivial) x le
    exact ⟨_,(mem _).mpr ⟨b,n⟩,i⟩
  obtain ⟨Y,t,_⟩ := (fits (FaceBlocks.nil _)).mpr (by rw [FaceBlocks.zero]; omega)
  refine ⟨V,D,R,Nat.le_trans (List.filter_sublist.length_le) l,g,⟨Y,t⟩,
    fun _ i => ((mem _).mp i).2,?_,?_⟩
  · intro X z
    have b := mt (fits _).mpr z
    obtain ⟨Y,_,v,n⟩ := fill g (r:=m+1) (A:=FaceBlocks.nil _) (B:=X) (fun _ i => i.elim)
      (by rw [FaceBlocks.zero]; omega) (by omega)
    exact ⟨Y,by omega,v,fun a => by have := (fits _).mp a; omega⟩
  intro X b
  have z := (fits _).mp b
  have c := (extensions g (U:=full V) (X:=X) (d:=num D X) (q:=m-num D X)
    (fun _ _ => trivial) rfl).1
  rw [show num D X+(m-num D X)=m by omega] at c
  exact BlockTools.mono (fun _ y => ⟨(mem _).mpr y.1,y.2⟩) c

theorem block (g : Ground D) (le : m ≤ num D U) (hw : m+1 ≤ w)
    (h : U=full V) :
    Build w m (bin (num D U) m) (fun i => if i=d then bin (num D U-d) (m-d) else 0) := by
  obtain ⟨_,_,_,l,s⟩ := allRanks g le hw h
  refine ⟨_,_,_,l,s.grd,s.ne,s.rows,s.width,?_⟩
  intro X i
  apply BlockTools.weaken _ (s.capacity X i)
  split
  next e => rw [e]; exact Nat.le_refl _
  exact Nat.zero_le _

theorem upper (le : w ≤ p) (hw : d+q+1 ≤ w) (hk : k ≤ bin (q+a) q) :
    FaceBuild.Realized p w d (d+q) k (bin (d+q+a) (d+q)) := by
  have n : num (List.finRange (d+q+a)) (full _)=d+q+a := by rw [allSize,List.length_finRange]
  have v := block (d:=d) (FaceBlocks.ground (d+q+a)) (by rw [n]; omega) hw (U:=full _) rfl
  rw [n] at v
  apply FaceBuild.realize v (by omega) le
  simp only [if_pos rfl,show d+q+a-d=q+a by omega,show d+q-d=q by omega]
  exact hk
end FaceComplete
