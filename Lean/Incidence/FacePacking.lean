import FaceCompress

namespace FacePacking
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront FacePack Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {H C : Family V} {U X : SetOf V}
  {d q a k u b p w : Nat}

def saves (d q a u b : Nat) :=
  ∃ (V : Type) (D : List V) (Ω : List (SetOf V)) (U : SetOf V) (H : Family V),
    Ground D ∧ Ground Ω ∧ Packing D Ω U H d q a u ∧ b ≤ num Ω H

structure Tier (q a k u : Nat) : Prop where
  hk : 2 ≤ k
  floor : bin (q+a-1) q < k
  deficit : k+u=bin (q+a) q
  slack : (a+1)*u ≤ bin (q+a) q

theorem density (t : Tier q a k u) : a*bin (q+a) q ≤ k*(a+1) := by
  have h := t.slack
  rw [Nat.succ_mul,← t.deficit] at h
  rw [← t.deficit,Nat.mul_add,Nat.mul_succ,Nat.mul_comm k a]
  omega

theorem necessary (s : Node D C (nil V) d q k) (t : Tier q a k u)
    (m : ¬Many (b+1) C) :
    saves d q a u (bin (d+q+a) (d+q)-b) := by
  obtain ⟨Ω,o⟩ := FaceMass.ground s.sup.g
  obtain ⟨U,H,_,h,l⟩ := FaceCompress.compress o s t.floor t.deficit (density t)
  have := FaceSlice.upper m (enumerate o C)
  exact ⟨_,_,_,_,_,s.sup.g,o,h,by omega⟩

theorem construct (le : w ≤ p) (hw : d+q+1 ≤ w) (t : Tier q a k u)
    (s : saves d q a u (bin (d+q+a) (d+q)-b)) :
    FaceBuild.Realized p w d (d+q) k b := by
  obtain ⟨V,D,Ω,U,H,g,o,h,v⟩ := s
  have m := FaceBuild.realize (k:=k) (d:=d) (build g o h t.deficit (by have := t.hk; omega) w hw)
    (by omega) le (by simp)
  obtain ⟨W,L,E,P,r,z,c,l,y,f,n⟩ := m
  exact ⟨W,L,E,P,r,z,c,l,y,f,fun j => n (BlockTools.weaken (by omega) j)⟩

/-- The finite packing test is exact for every proposed local budget.
    No assumption about how the input link was built is needed. -/
theorem criterion (le : w ≤ p) (hw : d+q+1 ≤ w) (t : Tier q a k u) :
    FaceBuild.Realized p w d (d+q) k b ↔ saves d q a u (bin (d+q+a) (d+q)-b) := by
  refine ⟨?_,construct le hw t⟩
  rintro ⟨V,D,E,P,g,z,_,l,_,c,n⟩
  rw [← z] at l
  obtain ⟨C,s,r⟩ := start g (linkLimit l) t.hk (certificate.mp c)
  exact necessary s t (fun m => n (FaceLink.count.mpr (BlockTools.mono (fun _ a => (r _ a).1) m)))

theorem bound (t : Tier q a k u) (no : ¬saves d q a u (b+1)) (w : Nat) :
    FaceExact.Lower w d q k (bin (d+q+a) (d+q)-b) := by
  intro V D E P g _ l _ c
  obtain ⟨C,s,r⟩ := start g l t.hk (certificate.mp c)
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨U,H,_,h,v⟩ := FaceCompress.compress o s t.floor t.deficit (density t)
  have a' : num Ω H ≤ b := Nat.le_of_not_gt (fun a => no ⟨_,_,_,_,_,g,o,h,a⟩)
  exact FaceLink.count.mpr (BlockTools.mono (fun _ v => (r _ v).1) ((many o).mpr (show bin (d+q+a) (d+q)-b ≤ num Ω C by omega)))

theorem exactValue (le : w ≤ p) (hw : d+q+1 ≤ w) (t : Tier q a k u)
    (yes : saves d q a u b) (no : ¬saves d q a u (b+1)) :
    FaceExact.Exact p w d q k (bin (d+q+a) (d+q)-b) := by
  obtain ⟨V,D,Ω,U,H,g,o,h,v⟩ := yes
  exact ⟨bound t no _,construct le hw t ⟨_,_,_,_,_,g,o,h,by omega⟩⟩

theorem trivialPacking (t : Tier q a k u) (d : Nat) : saves d q a u u := by
  let V := Fin (d+q+a)
  let D := List.finRange (d+q+a)
  let U := FaceBlocks.full V
  have g : Ground D := FaceBlocks.ground _
  have n : num D U=d+q+a := by rw [FaceBlocks.allSize,List.length_finRange]
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨X,_,i,e⟩ := fill g (A:=nil _) (B:=U) (r:=d) (fun _ t => t.elim)
    (by rw [FaceBlocks.zero]; omega) (by omega)
  have v := (FaceComplete.extensions g (q:=q) i e).1
  rw [n,show d+q+a-d=q+a by omega,← t.deficit] at v
  have m := (many o).mp (BlockTools.mono (Q:=layer D U (d+q)) (fun _ y => y.1) v)
  obtain ⟨H,_,j,b⟩ := fill o (A:=nil _) (B:=layer D U (d+q)) (r:=u)
    (fun _ t => t.elim) (by rw [FaceBlocks.zero]; omega) (by omega)
  refine ⟨V,D,Ω,U,H,g,o,⟨n,j,?_⟩,by omega⟩
  intro Y _
  rw [← b]
  exact Mass.mono _ (fun _ _ i => i.1)

theorem common (l : u*a ≤ q) : ¬saves d q a u (u+1) := by
  rintro ⟨V,D,Ω,U,H,g,o,t,b⟩
  obtain ⟨G,_,j,z⟩ := fill o (A:=nil _) (B:=H) (r:=u+1)
    (fun _ t => t.elim) (by rw [FaceBlocks.zero]; omega) b
  let A := fun x => U x ∧ ∀ W, G W → W x
  have i : sub A U := fun _ r => r.1
  have c := Mass.massCover D (MoonBound.inside Ω G) (rest U A) (fun W x => ¬W x)
    (k:=a) (by
      rintro x _ ⟨p,n⟩
      apply Classical.byContradiction
      intro no
      exact n ⟨p,fun W e => Classical.byContradiction fun f => no ⟨_,Mass.mem.mpr ⟨o.all _,e⟩,f⟩⟩)
    (by
      intro W p
      obtain ⟨s,m⟩ := t.level _ (j _ (Mass.mem.mp p).2)
      have r := splitSize D s
      have := t.n
      apply Nat.le_trans _ (show num D (rest U W) ≤ a by omega)
      exact Mass.mono _ (fun _ _ y => ⟨y.1.1,y.2⟩))
  change num D (rest U A) ≤ num Ω G*a at c
  rw [z,Nat.succ_mul] at c
  have v := splitSize D i
  have n := t.n
  obtain ⟨X,_,s,m⟩ := fill g (A:=nil _) (B:=A) (r:=d) (fun _ p => p.elim)
    (by rw [FaceBlocks.zero]; omega) (by omega)
  have r : num Ω G ≤ u := Nat.le_trans
    (Mass.mono Ω (fun W _ p => ⟨j W p,fun x e => (s x e).2 W p⟩)) (t.bound X ⟨comp s i,m⟩)
  omega

theorem closed (le : w ≤ p) (hw : d+q+1 ≤ w) (t : Tier q a k u) (l : u*a ≤ q) :
    FaceExact.Exact p w d q k (bin (d+q+a) (d+q)-u) :=
  exactValue le hw t (trivialPacking t d) (common l)
end FacePacking
