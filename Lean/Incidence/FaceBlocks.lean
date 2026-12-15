import CoreTruss
import FaceJump

namespace FaceBlocks
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink Cone
open Mass (num)
variable {V W : Type} {D : List V} {L : List W} {R : List (SetOf V)} {S : List (SetOf W)}
  {w m n a b d k : Nat} {f g h : Nat → Nat}

def both (D : List V) (L : List W) : List (V ⊕ W) := D.map Sum.inl ++ L.map Sum.inr
def left (X : SetOf (V ⊕ W)) := fun v => X (.inl v)
def right (X : SetOf (V ⊕ W)) := fun v => X (.inr v)
def merge (A : SetOf V) (B : SetOf W) : SetOf (V ⊕ W) := Sum.elim A B
def full (V : Type) : SetOf V := fun _ => True
def nil (V : Type) : SetOf V := fun _ => False

theorem ground (n : Nat) : Ground (List.finRange n) := ⟨CoreTruss.ndFin n, CoreTruss.memFin⟩

theorem unionGround (u : Ground D) (v : Ground L) : Ground (both D L) := by
  constructor
  · unfold both
    rw [List.Nodup,List.pairwise_append]
    refine ⟨CoreTruss.ndMap u.nd _ (fun _ _ => Sum.inl.inj),
      CoreTruss.ndMap v.nd _ (fun _ _ => Sum.inr.inj),?_⟩
    simp
  rintro (x|y)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,u.all _,rfl⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨y,v.all _,rfl⟩)

theorem add (D : List V) (L : List W) (X : SetOf (V ⊕ W)) :
    num (both D L) X = num D (left X) + num L (right X) := by
  simp [num,MoonBound.inside,both,List.filter_map,Function.comp_def,left,right]

theorem zero (D : List V) : num D (nil V)=0 := by simp [nil,num,MoonBound.inside]
theorem allSize (D : List V) : num D (full V)=D.length := Mass.fullMass D (fun _ _ => trivial)

def fits (R : List (SetOf V)) (X T : SetOf V) := T ∈ R ∧ sub X T
def faces (R : List (SetOf V)) : Family V := fun X => ∃ T, fits R X T

structure Shape (D : List V) (R : List (SetOf V)) (w m : Nat) (f : Nat → Nat) : Prop where
  grd : Ground D
  ne : ∃ A, A ∈ R
  rows : ∀ A, A ∈ R → num D A=m
  width : bounded D w (faces R)
  capacity : ∀ X, faces R X → Many (f (num D X)) (fits R X)

def Build (w m a : Nat) (f : Nat → Nat) : Prop :=
  ∃ (V : Type) (D : List V) (R : List (SetOf V)), R.length ≤ a ∧ Shape D R w m f

theorem her : hereditary (faces R) := by
  rintro X Y i ⟨T,a,u⟩
  exact ⟨T,a,comp i u⟩

theorem capSize (s : Shape D R w m f) : limit D m (faces R) := by
  rintro X ⟨T,a,i⟩
  rw [← s.rows _ a]
  exact Mass.mono D (fun x _ => i x)

theorem maximalRows (t : maximal (faces R) (X : SetOf V)) : X ∈ R := by
  obtain ⟨T,a,i⟩ := t.1
  rwa [antisym i (t.2 T ⟨T,a,reflSub _⟩ i)]

theorem support (s : Shape D R w m f) (le : k ≤ f d) : cert D d m k (faces R) := by
  refine ⟨fun T => T ∈ R,s.ne,fun _ a => ⟨⟨_,a,reflSub _⟩,s.rows _ a⟩,?_⟩
  intro W a X i e
  exact BlockTools.weaken (by rwa [e]) (s.capacity X ⟨_,a,i⟩)

def product (R : List (SetOf V)) (S : List (SetOf W)) :=
  R.flatMap fun A => S.map (merge A)

theorem split (X : SetOf (V ⊕ W)) :
    faces (product R S) X ↔ faces R (left X) ∧ faces S (right X) := by
  constructor
  · rintro ⟨T,t,i⟩
    obtain ⟨A,a,b⟩ := List.mem_flatMap.mp t
    obtain ⟨B,u,rfl⟩ := List.mem_map.mp b
    exact ⟨⟨A,a,fun _ => i (.inl _)⟩,⟨B,u,fun _ => i (.inr _)⟩⟩
  rintro ⟨⟨A,a,i⟩,⟨B,b,j⟩⟩
  refine ⟨merge A B,List.mem_flatMap.mpr ⟨A,a,List.mem_map.mpr ⟨B,b,rfl⟩⟩,?_⟩
  rintro (x|y)
  · exact i x
  exact j y

theorem times {X : SetOf (V ⊕ W)} (u : Many a (fits R (left X))) (v : Many b (fits S (right X))) :
    Many (a*b) (fits (product R S) X) := by
  by_cases z : b=0
  · rw [z,Nat.mul_zero]; exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨A,p,inj⟩ := u
  let Q := fun (i : Fin a) T => fits (product R S) X T ∧ left T=A i
  have each (i) : Many b (Q i) := by
    apply mapMany (fun B T => right T=B) _ (fun _ _ _ e j => e.symm.trans j) v
    rintro B ⟨t,j⟩
    refine ⟨merge (A i) B,⟨⟨List.mem_flatMap.mpr ⟨_,(p i).1,List.mem_map.mpr ⟨_,t,rfl⟩⟩,?_⟩,rfl⟩,rfl⟩
    rintro (x|y)
    · exact (p i).2 x
    exact j y
  exact BlockTools.mono (fun _ ⟨_,u⟩ => u.1)
    (multiply (by omega) each (fun _ _ _ t j => inj _ _ (t.2.symm.trans j.2)))

theorem pair (u : Shape D R w m f) (v : Shape L S w n g)
    (le : ∀ i j, i ≤ m → j ≤ n → h (i+j) ≤ f i * g j) :
    Shape (both D L) (product R S) w (m+n) h := by
  obtain ⟨A,a⟩ := u.ne
  obtain ⟨B,b⟩ := v.ne
  refine ⟨unionGround u.grd v.grd,
    ⟨_,List.mem_flatMap.mpr ⟨A,a,List.mem_map.mpr ⟨B,b,rfl⟩⟩⟩,?_,?_,?_⟩
  · intro T t
    obtain ⟨Y,y,i⟩ := List.mem_flatMap.mp t
    obtain ⟨Z,z,rfl⟩ := List.mem_map.mp i
    rw [add]
    change num D Y+num L Z=m+n; rw [u.rows Y y,v.rows Z z]
  · intro X bad
    by_cases l : faces R (left X)
    · obtain ⟨Y,t,i,o⟩ := v.width _ (fun r => bad ((split X).mpr ⟨l,r⟩))
      refine ⟨merge (nil V) Y,?_,?_,fun f => o ((split _).mp f).2⟩
      · rw [add]; change num D (nil V)+num L Y ≤ w; rw [zero,Nat.zero_add]; exact t
      rintro (x|y)
      · exact False.elim
      exact i y
    obtain ⟨Y,t,i,o⟩ := u.width _ l
    refine ⟨merge Y (nil W),?_,?_,fun f => o ((split _).mp f).1⟩
    · rw [add]; change num D Y+num L (nil W) ≤ w; rw [zero]; exact t
    rintro (x|y)
    · exact i x
    exact False.elim
  intro X p
  obtain ⟨i,j⟩ := (split X).mp p
  rw [add]
  exact BlockTools.weaken (le _ _ (capSize u _ i) (capSize v _ j))
    (times (u.capacity _ i) (v.capacity _ j))

theorem combine (u : Build w m a f) (v : Build w n b g)
    (le : ∀ i j, i ≤ m → j ≤ n → h (i+j) ≤ f i * g j) :
    Build w (m+n) (a*b) h := by
  obtain ⟨_,D,R,l,p⟩ := u
  obtain ⟨_,L,S,r,q⟩ := v
  exact ⟨_,_,_,Nat.le_trans (NetRoute.flat (b:=b) (fun _ _ => by rw [List.length_map]; exact r))
    (Nat.mul_le_mul_right b l),pair p q le⟩
end FaceBlocks
