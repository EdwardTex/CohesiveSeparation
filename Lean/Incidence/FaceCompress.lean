import FacePack

namespace FaceCompress
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront FacePack Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {H C : Family V} {U X : SetOf V}
  {d q a k u b j n : Nat} {x : V}

def sectionAt (C : Family V) (x : V) := fun T => ∃ W, pin C x W ∧ drop W x=T

theorem remove (o : Ground Ω) (s : Node D C (nil V) (d+1) q k) (i : used C x) :
    Node D (sectionAt C x) (nil V) d q k ∧
    sub (used (sectionAt C x)) (drop (used C) x) ∧ num Ω (sectionAt C x) ≤ num Ω (pin C x) := by
  have g := s.sup.g
  have len (T) (t : sectionAt C x T) : num D T=d+q := by
    obtain ⟨W,⟨v,p⟩,rfl⟩ := t
    have := (FaceSpread.rows s _ v).2
    have := FaceRows.minus g p
    omega
  have z := shrink s (x:=x) ⟨i,fun t => t⟩
  have single (W) (t : pin C x W) : put (drop W x) x=W := by
    apply same g (fun _ b => b.elim And.left (fun e => e.symm ▸ t.2))
    rw [plus g _ (fun h => h.2 rfl),FaceRows.minus g t.2]
  obtain ⟨W,v⟩ := z.sup.ne
  refine ⟨⟨⟨g,s.sup.hk,⟨_,W,v,rfl⟩,
    fun _ _ p t l => same g l ((len _ p).trans (len _ t).symm),?_⟩,
    fun _ t => ⟨fun _ h => h.elim,by rw [FaceBlocks.zero,Nat.zero_add,len _ t]⟩⟩,?_,?_⟩
  · rintro Y ⟨_,⟨T,p,rfl⟩,l⟩ e
    have m := z.sup.rows Y ⟨T,p,fun _ j => (l _ j).1⟩ e
    apply mapMany (fun A B => pin C x A ∧ drop A x=B) _ _ m
    · exact fun _ h => ⟨_,⟨⟨_,h.1,rfl⟩,fun _ b => ⟨h.2 _ b,(l _ b).2⟩⟩,h.1,rfl⟩
    rintro A B _ ⟨p,rfl⟩ ⟨j,m⟩
    rw [← single _ j,m,single _ p]
  · rintro y ⟨_,⟨T,p,rfl⟩,j⟩
    exact ⟨⟨_,p.1,j.1⟩,j.2⟩
  apply (many o).mp
  apply mapMany (fun T W => drop W x=T) _ (fun _ _ _ p j => p.symm.trans j)
    (enumerate o (sectionAt C x))
  exact fun _ ⟨_,h,e⟩ => ⟨_,h,e⟩

theorem minimum {x : V} (f : V → Nat) {A : SetOf V} (p : A x) :
    ∃ y, A y ∧ ∀ z, A z → f y ≤ f z := by
  by_cases t : ∀ z, A z → f x ≤ f z
  · exact ⟨_,p,t⟩
  obtain ⟨z,h⟩ := Classical.not_forall.mp t
  obtain ⟨i,b⟩ := Classical.not_imp.mp h
  exact minimum f i
termination_by f x
decreasing_by omega

theorem rate {scale r : Nat} (o : Ground Ω) (s : Node D C X d q k) (h : bin (q+a-1) q < k)
    (z : scale*bin (q+a) q ≤ k*r) : scale*bin (d+q+a) (d+q) ≤ num Ω C*r := by
  induction d generalizing C X with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.le_trans z (Nat.mul_le_mul_right _ ((many o).mp (rows s)))
  | succ d ih =>
    obtain ⟨T,t⟩ := s.sup.ne
    obtain ⟨x,p,n⟩ := gap (D:=D) (A:=X) (B:=T) (by rw [(s.len _ t).2]; omega)
    obtain ⟨y,j,r⟩ := minimum (fun y => num Ω (pin C y)) (A:=free C X) (x:=x) ⟨⟨_,t,p⟩,n⟩
    have w := Nat.le_trans (Nat.mul_le_mul_right _ (vertices s h)) (pay Ω s (fun _ i => r _ i))
    have l := Nat.mul_le_mul_left (d+1+q+a) (ih (shrink s j))
    rw [← Nat.mul_assoc _ (num Ω (pin C y)) _] at l
    have v := Nat.le_trans l (Nat.mul_le_mul_right _ w)
    rw [show d+1+q=d+q+1 by omega] at v ⊢
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (d+q))
    rw [Nat.mul_assoc,FaceFront.shift,Nat.mul_left_comm scale,Nat.mul_right_comm (num Ω C)]
    exact v

theorem density (o : Ground Ω) (s : Node D C X d q k) (h : bin (q+a-1) q < k)
    (z : a*bin (q+a) q ≤ k*(a+1)) : a*bin (d+q+a) (d+q) ≤ num Ω C*(a+1) := by
  exact rate o s h z

theorem saving (cash : (j+1+a+1)*b ≤ n*(j+1)) (den : a*bin (j+a) j ≤ b*(a+1)) :
    bin (j+1+a) (j+1)+b ≤ n+bin (j+a) j := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [Nat.add_mul,Nat.add_mul,FaceFront.shift,Nat.add_mul (j+1) a,
    Nat.mul_comm (j+1) (bin _ _)]
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (j+1) b,Nat.mul_comm a b] at cash
  rw [Nat.mul_succ] at den
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem compress (o : Ground Ω) (s : Node D C (nil V) d q k) (h : bin (q+a-1) q < k)
    (e : k+u=bin (q+a) q) (z : a*bin (q+a) q ≤ k*(a+1)) :
    ∃ U H, sub U (used C) ∧ Packing D Ω U H d q a u ∧
      bin (d+q+a) (d+q) ≤ num Ω C + num Ω H := by
  induction d generalizing C with
  | zero =>
    have g := s.sup.g
    have l := vertices s h
    rw [FaceSpread.sameFree,Nat.zero_add] at l
    obtain ⟨U,_,j,r⟩ := fill g (r:=q+a) (A:=nil _) (B:=used C)
      (fun _ t => t.elim) (by rw [FaceBlocks.zero]; omega) l
    obtain ⟨H,_,v,b⟩ := fill o (r:=u) (A:=nil _) (B:=layer D U q) (fun _ t => t.elim)
      (by rw [FaceBlocks.zero]; omega) (by rw [cells g o,r]; omega)
    have m := (many o).mp (rows s)
    refine ⟨U,H,j,⟨by omega,by rw [Nat.zero_add]; exact v,?_⟩,by rw [Nat.zero_add]; omega⟩
    intro X _
    rw [← b]
    exact Mass.mono _ (fun _ _ t => t.1)
  | succ d ih =>
    have g := s.sup.g
    have l := vertices s h
    rw [FaceSpread.sameFree] at l
    by_cases eq : num D (used C)=d+1+q+a
    · have v := splitSize Ω (FaceSpread.rows s)
      rw [cells g o,eq] at v
      exact ⟨_,_,reflSub _,atMin o s h e eq,Nat.le_of_eq v⟩
    obtain ⟨x,p,_⟩ := gap (D:=D) (A:=nil _) (B:=used C) (by rw [FaceBlocks.zero]; omega)
    obtain ⟨y,i,r⟩ := minimum (fun y => num Ω (pin C y)) p
    have b := pay Ω s (fun _ j => r _ j.1)
    rw [FaceSpread.sameFree] at b
    have v := Nat.le_trans (Nat.mul_le_mul_right _ (show d+1+q+a+1 ≤ num D (used C) by omega)) b
    rw [show d+1+q=d+q+1 by omega] at v
    have t := saving v (density o (shrink s (x:=y) ⟨i,fun t => t⟩) h z)
    obtain ⟨a',j,w⟩ := remove o s i
    obtain ⟨U,H,c,f,small⟩ := ih a'
    obtain ⟨a'',le⟩ := enlarge g o f (x:=y) (fun m => (j _ (c _ m)).2 rfl)
    refine ⟨_,_,fun _ b => b.elim (fun u => (j _ (c _ u)).1) (fun m => m.symm ▸ i),a'',?_⟩
    rw [show d+1+q=d+q+1 by omega]
    omega
end FaceCompress
