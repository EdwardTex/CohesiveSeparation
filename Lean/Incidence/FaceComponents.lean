import FaceCluster
import FaceEighteen

namespace FaceComponents
open DeltaFamily FaceCount FaceBranch FaceProduct FaceDeficit FaceRows FaceCluster Cone
open FaceCube (used tops)
open FaceMix (independent mix fixed agree fromRow self expandWith finishWith)
open FaceEighteen (patterns)
open Mass (num)
variable {V : Type} {C P R : Family V} {D : List V} {Z Y I W T X : SetOf V}
  {p q : Nat} {x : V}

/-- A physical obstruction to mixing would be a crossing edge. -/
theorem split (b : Base D p q C P X) (e : Edge D p C Z) :
    independent C P (zone D p C Z) := by
  intro A B a t u v
  apply Classical.byContradiction
  intro n
  obtain ⟨Y,l,i,f⟩ := b.site.width _ n
  have h : sub Y (used C) := fun _ j =>
    (i _ j).elim (fun m => u _ m.2) (fun m => v _ m.2)
  have g := exactSize b.rich h l (missing b.site f)
  by_cases r : touches C Z Y
  · exact f (b.site.her _ _ (fun _ j => (FaceMix.inside ⟨Y,g,r,j⟩).mp (i _ j)) a)
  exact f (b.site.her _ _ (fun _ j => (FaceMix.outside
    (fun c => r (closed b e g j c))).mp (i _ j)) t)

/-- Pick one representative row for each omission. -/
theorem reps (b : Base D p q C P X) (e : Edge D p C Z) :
    ∃ f : Fin p → SetOf V, patterns C (zone D p C Z) p (fun W => ∃ i, W = f i) := by
  have a := enumerate b.site.g Z
  rw [e.size] at a
  obtain ⟨g,u,v⟩ := a
  have existsRow (i) : ∃ W, single C Z (g i) W := (drops b.site.g b.rich e).2 _ (u i)
  let f := fun i => Classical.choose (existsRow i)
  have t (i) : single C Z (g i) (f i) := Classical.choose_spec (existsRow i)
  have inj (i j) (y : agree (zone D p C Z) (f i) (f j)) : i=j := by
    apply v
    apply Classical.byContradiction
    intro k
    exact avoid e.miss (t i) ((y _ (into e _ (u i))).mpr ((t j).2 _ ⟨u i,k⟩))
  refine ⟨f,⟨f,fun i => ⟨i,rfl⟩,fun i j eq => inj _ _ (fun _ _ => by rw [eq])⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (t i).1
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ y
  exact congrArg f (inj i j y)

theorem extra (b : Base D p q C P X) (e : Edge D p C Z)
    (r : patterns C (zone D p C Z) (p+1) R) : Many (p*(2*p)) (tops P X) := by
  obtain ⟨x,i,c⟩ := center b e
  obtain ⟨W,w⟩ := (drops b.site.g b.rich e).2 _ i
  have h := b.site.hp
  have cost : p*(2*p) ≤ (p+1)*(2*p-1) := by
    have z : p*(2*p-1)+p=p*(2*p) := by rw [←Nat.mul_succ,show (2*p-1).succ=2*p by omega]
    rw [Nat.succ_mul p]
    omega
  apply BlockTools.weaken cost
  apply finishWith (U:=W) b.site.g b.site.her b.site.ok (split b e)
    r.1 r.2.1 r.2.2 (by omega)
  exact BlockTools.mono (fun _ t => ⟨fromRow b.site.ok t.1,constant b e c w t⟩) (branch b e i)

/-- A component with more than p patterns pays for the target immediately.
    Otherwise any 2p-1 rows contain two agreeing on that component. -/
theorem repeatPattern (b : Base D p q C P X) (e : Edge D p C Z)
    (few : ¬Many (p*(2*p)) (tops P X)) (m : Many (2*p-1) R)
    (row : ∀ W, R W → C W) :
    ∃ W T, R W ∧ R T ∧ W ≠ T ∧ agree (zone D p C Z) W T := by
  obtain ⟨f,r⟩ := reps b e
  have cover (W) (w : C W) : ∃ i, agree (zone D p C Z) W (f i) := by
    apply Classical.byContradiction
    intro n
    apply few
    refine extra b e (FaceEighteen.insert r w ?_)
    rintro _ ⟨i,rfl⟩ j
    exact n ⟨i,j⟩
  apply Classical.byContradiction
  intro no
  have many : Many (2*p-1) (fun _ : Fin p => True) := by
    apply mapMany (fun W i => R W ∧ agree (zone D p C Z) W (f i)) _ _ m
    · intro W w
      obtain ⟨i,a⟩ := cover _ (row _ w)
      exact ⟨i,trivial,w,a⟩
    rintro W T i ⟨w,a⟩ ⟨t,c⟩
    exact Classical.byContradiction fun n =>
      no ⟨_,_,w,t,n,fun _ j => (a _ j).trans (c _ j).symm⟩
  have := BlockTools.finite _ many
  have := b.site.hp
  omega

theorem second (b : Base D p q C P X) (e : Edge D p C Z) (a : central D p C Z x)
    (m : Many (2*p-1) (single C Z x)) :
    ∃ Y, Edge D p C Y ∧ ¬touches C Z Y := by
  have h := b.site.hp
  obtain ⟨W,T,w,t,n⟩ := HubTruss.pair (BlockTools.weaken (by omega) m)
  obtain ⟨y,i,j⟩ := differ b.site w.1 t.1 n
  obtain ⟨Y,f,v,_⟩ := blocker b t.1 ⟨_,w.1,i⟩ j
  exact ⟨Y,f,fun k => j ((constant b e a w t _ ⟨Y,f,k,v⟩).mp i)⟩

theorem product (b : Base D p q C P X) (e : Edge D p C Z) :
    Many (p*(2*p)) (tops P X) := by
  apply Classical.byContradiction
  intro few
  obtain ⟨x,i,c⟩ := center b e
  have m := branch b e i
  obtain ⟨Y,f,n⟩ := second b e c m
  obtain ⟨W,T,w,t,j,a⟩ := repeatPattern b f few m (fun _ g => g.1)
  let B := fun U => fixed C P X U ∧ agree (zone D p C Y) W U ∧ agree (zone D p C Z) W U
  have two : Many 2 B := by
    have one : Many 1 (fun U => U=T) := ⟨fun _ => T,fun _ => rfl,fun _ _ _ => by omega⟩
    apply BlockTools.mono _ (BlockTools.addOne W one j)
    rintro U (rfl|rfl)
    · exact ⟨fromRow b.site.ok w.1,self _ _,self _ _⟩
    exact ⟨fromRow b.site.ok t.1,a,constant b e c w t⟩
  obtain ⟨_,r,u,v⟩ := reps b f
  obtain ⟨_,s,g,h⟩ := reps b e
  have z := expandWith (U:=W) (W:=W) b.site.her b.site.ok (split b f)
    (separate b e f n) r u v (by decide : 0 < 2) two
  apply few
  rw [Nat.mul_comm 2 p]
  exact finishWith b.site.g b.site.her b.site.ok (split b e) s g h
    (by have := b.site.hp; omega : 0 < p*2) z

theorem baseCase (s : Site D p (2*p-3) q C P X) :
    Many (p*(2*p)) (tops P X) := by
  by_cases big : Many (p*(2*p)) C
  · exact BlockTools.mono s.ok big
  have h := s.hp
  have eq : rate (p-1) (2*p-3+2) = p*(2*p) := by
    rw [show 2*p-3+2 = 1+(p-1)*2 by omega,shift (by omega),base (by omega : 1 < p-1),
      show p-1+1=p by omega,Nat.pow_succ,Nat.pow_one,Nat.mul_assoc,Nat.mul_comm p 2]
  have a := density s (by omega) (by rw [eq]; exact big)
  obtain ⟨Z,u,g,j⟩ := physical s
  exact product ⟨s,a,big⟩ (exactSize a u j (missing s g))
end FaceComponents
