import FaceBuild

namespace FaceRing
open DeltaFamily FaceCount FaceProduct FaceBranch FaceBlocks Cone
open Mass (num)
variable {V W I J : Type} {D : List V} {L : List W} {A : List I} {B : List J} {H : V → I → Prop} {G : W → J → Prop}
  {w t m n r e f a b : Nat}

def row (H : V → I → Prop) (y : I) : SetOf V := fun x => ¬H x y
def avoids (H : V → I → Prop) : Family V := fun X => ∃ y, sub X (row H y)

def hits (H : V → I → Prop) (X : SetOf V) := fun y => ∃ x, X x ∧ H x y

/-- Any i points together rule out at most 2i+e rows.
    Every row omits exactly r points. -/
structure Mask (D : List V) (A : List I) (H : V → I → Prop) (w r e : Nat) : Prop where
  grd : Ground D
  indices : Ground A
  size : 0 < A.length
  pos : 0 < r
  degree : ∀ y, num D (row H y)+r=D.length
  load : ∀ X, num A (hits H X) ≤ 2*num D X+e
  sep : ∀ y z, row H y = row H z → y=z
  width : bounded D w (avoids H)

def Pattern (a n w r e : Nat) : Prop :=
  ∃ (V I : Type) (D : List V) (A : List I) (H : V → I → Prop),
    D.length=a ∧ A.length=n ∧ Mask D A H w r e

abbrev Ring (n w : Nat) := Pattern n n w 2 0

def sum (H : V → I → Prop) (G : W → J → Prop) : (V ⊕ W) → (I ⊕ J) → Prop
  | .inl x, .inl y => H x y
  | .inr x, .inr y => G x y
  | _, _ => False

theorem eitherSide (X : SetOf (V ⊕ W)) :
    avoids (sum H G) X ↔ avoids H (left X) ∨ avoids G (right X) := by
  constructor
  · rintro ⟨(x|y),i⟩
    · exact .inl ⟨x,fun _ => i (.inl _)⟩
    exact .inr ⟨y,fun _ => i (.inr _)⟩
  rintro (⟨x,i⟩|⟨y,j⟩)
  · refine ⟨.inl x,?_⟩
    rintro (u|v)
    · exact i u
    exact fun _ a => a
  refine ⟨.inr y,?_⟩
  rintro (u|v)
  · exact fun _ a => a
  exact j v

theorem distinct (u : Mask D A H w r e) (x : I) (y : J) :
    row (sum H G) (.inl x) ≠ row (sum H G) (.inr y) := by
  intro e
  have a := congrArg left e
  have b : num D (row H x) = D.length := by
    rw [show row H x=left (row (sum H G) (.inl x)) from rfl,a]
    exact Mass.fullMass _ (fun _ _ t => t)
  have := u.degree x
  have := u.pos
  omega

theorem append (u : Mask D A H w r e) (v : Mask L B G t r f) :
    Mask (both D L) (both A B) (sum H G) (w+t) r (e+f) := by
  have len : (both D L).length=D.length+L.length := by simp [both]
  refine ⟨unionGround u.grd v.grd,unionGround u.indices v.indices,by simp [both]; have := u.size; omega,u.pos,?_,?_,?_,?_⟩
  · rintro (x|y) <;> rw [add,len]
    · have a : num L (right (row (sum H G) (.inl x)))=L.length :=
        Mass.fullMass _ (fun _ _ t => t)
      rw [a]; change num D (row H x)+L.length+r=_
      have := u.degree x
      omega
    have a : num D (left (row (sum H G) (.inr y)))=D.length :=
      Mass.fullMass _ (fun _ _ t => t)
    rw [a]; change D.length+num L (row G y)+r=_
    have := v.degree y
    omega
  · intro X
    rw [add,add]
    have l : num A (left (hits (sum H G) X)) ≤ num A (hits H (left X)) := by
      apply Mass.mono
      rintro y _ ⟨(x|x),i,j⟩
      · exact ⟨x,i,j⟩
      exact False.elim j
    have a : num B (right (hits (sum H G) X)) ≤ num B (hits G (right X)) := by
      apply Mass.mono
      rintro y _ ⟨(x|x),i,j⟩
      · exact False.elim j
      exact ⟨x,i,j⟩
    have := u.load (left X)
    have := v.load (right X)
    omega
  · rintro (x|y) (z|a) e
    · exact congrArg Sum.inl (u.sep x z (congrArg left e))
    · exact (distinct u x a e).elim
    · exact (distinct u z y e.symm).elim
    exact congrArg Sum.inr (v.sep y a (congrArg right e))
  intro X b
  obtain ⟨Y,l,i,j⟩ := u.width (left X) (fun a => b ((eitherSide _).mpr (.inl a)))
  obtain ⟨Z,r,o,p⟩ := v.width (right X) (fun a => b ((eitherSide _).mpr (.inr a)))
  refine ⟨merge Y Z,by rw [add]; exact Nat.add_le_add l r,?_,fun a => ((eitherSide _).mp a).elim j p⟩
  rintro (x|y)
  · exact i x
  exact o y

theorem plus (u : Pattern a n w r e) (v : Pattern b m t r f) :
    Pattern (a+b) (n+m) (w+t) r (e+f) := by
  obtain ⟨_,_,D,A,H,i,j,x⟩ := u
  obtain ⟨_,_,L,B,G,l,k,y⟩ := v
  exact ⟨_,_,_,_,_,by simp [both,i,l],by simp [both,j,k],append x y⟩

theorem toBuild (u : Pattern a n t r e) (b : t ≤ w) :
    Build w (a-r) n (fun i => n-2*i-e) := by
  obtain ⟨V,I,D,A,H,rfl,rfl,u⟩ := u
  let R := A.map (row H)
  have eq : faces R=avoids H := by
    apply antisym
    · rintro X ⟨Y,l,j⟩
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp l
      exact ⟨x,j⟩
    rintro X ⟨x,j⟩
    exact ⟨_,List.mem_map.mpr ⟨x,u.indices.all _,rfl⟩,j⟩
  have ex : ∃ x, x ∈ A := List.exists_mem_of_ne_nil A (by have := u.size; intro e; simp [e] at this)
  obtain ⟨x,i⟩ := ex
  refine ⟨_,D,R,by simp [R],u.grd,⟨_,List.mem_map.mpr ⟨x,i,rfl⟩⟩,?_,?_,?_⟩
  · intro A a
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp a
    have := u.degree y
    omega
  · rw [eq]
    intro X z
    obtain ⟨A,l,t,o⟩ := u.width _ z
    exact ⟨_,Nat.le_trans l b,t,o⟩
  intro X _
  let P := fun y => sub X (row H y)
  have c := u.load X
  have s : num A (full I) ≤ num A P + num A (hits H X) := by
    apply Mass.union
    intro y _ _
    by_cases z : hits H X y
    · exact .inr z
    exact .inl (fun _ j h => z ⟨_,j,h⟩)
  rw [allSize] at s
  apply BlockTools.weaken (show A.length-2*num D X-e ≤ num A P by omega)
  exact mapMany (fun y A => row H y=A)
    (fun y p => ⟨_,⟨List.mem_map.mpr ⟨_,u.indices.all y,rfl⟩,p⟩,rfl⟩)
    (fun _ _ _ i j => u.sep _ _ (i.trans j.symm)) (enumerate u.indices P)
end FaceRing
