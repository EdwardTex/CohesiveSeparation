import FaceSelect

namespace FaceTouch
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict FaceSelect Cone
open FaceFacetGrowth (sectionRows)
open FaceCube (compat used)
open Mass (num)
variable {I V : Type} {L : List I} {D : List V} {Ω : List (SetOf V)}
  {C P : Family V} {X W : SetOf V} {A : I → SetOf V} {S : SetOf I}
  {d q k b : Nat}

theorem box (l : Ground L) (g : Ground D) (o : Ground Ω)
    (v : num L S=q) (len : fixed D C X q)
    (card : ∀ i, S i → num D (A i) ≤ b)
    (away : ∀ i, S i → ∀ x, A i x → ¬X x)
    (dis : ∀ i j x, A i x → A j x → i=j)
    (hit : ∀ T, C T → ∀ i, S i → ∃ x, T x ∧ A i x) :
    num Ω C ≤ b^q := by
  induction q generalizing S X C with
  | zero =>
    rw [Nat.pow_zero]
    exact Mass.solo o.nd (x:=X) (fun T _ t =>
      (same g (len _ t).1 (by rw [(len _ t).2,Nat.add_zero])).symm)
  | succ q ih =>
    obtain ⟨i,j,_⟩ := gap (D:=L) (A:=FaceBlocks.nil _) (B:=S) (by rw [FaceBlocks.zero,v]; omega)
    have z := FaceRows.minus l j
    have a := Mass.massCover Ω (MoonBound.inside D (A i)) C (fun x T => T x)
      (k:=b^q) (fun T _ h => by
        obtain ⟨x,r,p⟩ := hit T h i j
        exact ⟨_,Mass.mem.mpr ⟨g.all _,p⟩,r⟩) (by
        intro x t
        have p := (Mass.mem.mp t).2
        apply ih (S:=drop S i) (C:=pin C x) (by omega) (FaceMass.next g len (away _ j _ p))
          (fun _ u => card _ u.1)
        · intro y f u a r
          exact r.elim (away _ f.1 _ a) (fun e => f.2 (dis y i _ a (e.symm ▸ p)))
        exact fun _ h y f => hit _ h.1 _ f.1)
    rw [Nat.pow_succ']
    exact Nat.le_trans a (Nat.mul_le_mul_right _ (card i j))

structure Groups (D : List V) (P C : Family V) (A : I → SetOf V) (b : Nat) : Prop where
  sz : ∀ i, num D (A i)=b+1
  excl : ∀ i, group P (A i)
  dis : ∀ i j x, A i x → A j x → i=j
  hits : ∀ T, C T → ∀ i, ∃ x, T x ∧ A i x

theorem freeSize (l : Ground L) (g : Ground D) (u : Groups D P C A b)
    (w : C W) (p : P W) (S : SetOf I) :
    num D (fun x => W x ∧ ∃ i, S i ∧ A i x)=num L S := by
  let R := fun x => W x ∧ ∃ i, S i ∧ A i x
  have left (i) (t : S i) : 1 ≤ num D (fun x => R x ∧ A i x) := by
    obtain ⟨x,h,j⟩ := u.hits _ w i
    exact Mass.one (g.all x) ⟨⟨h,i,t,j⟩,j⟩
  have right (x) (t : R x) : 1 ≤ num L (fun i => S i ∧ A i x) := by
    obtain ⟨i,h,j⟩ := t.2
    exact Mass.one (l.all i) ⟨h,j⟩
  have m := rectangle L D S R A left (n:=1) (fun x t => by
    obtain ⟨i,_,v⟩ := t.2
    exact Mass.solo l.nd (x:=i) (fun _ _ a => u.dis _ _ _ a.2 v))
  have n := rectangle D L R S (fun x i => A i x) right (n:=1) (fun i _ => by
    obtain ⟨x,h,j⟩ := u.hits _ w i
    exact Mass.solo g.nd (x:=x) (fun _ _ a => u.excl _ _ _ a.2 j ⟨_,p,a.1.1,h⟩))
  simpa using Nat.le_antisymm n m

theorem touched (l : Ground L) (o : Ground Ω) (u : Groups D P C A b)
    (ok : sub C P) (s : Node D C (FaceBlocks.nil V) d q k) (lo : b^q < k)
    (y : I → V) (out : ∀ i, ¬A i (y i)) (ban : ∀ i, ∃ x, A i x ∧ ¬compat P x (y i))
    (w : C W) : num L (fun i => W (y i)) + 3 ≤ 3*q := by
  have g := s.sup.g
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨S,j,n,r⟩ := independent l (fun i v => A v (y i))
    (fun _ _ _ i v => u.dis _ _ _ i v) out bad
  let J := fun x => W x ∧ ∃ i, S i ∧ A i x
  let X := rest W J
  have z : num D J=q := (freeSize l g u w (ok W w) S).trans n
  have sz := (FaceSpread.rows s _ w).2
  have e : num D X=d := by
    have f := splitSize D (A:=J) (B:=W) (fun _ t => t.1)
    unfold X; omega
  have v := (FaceFacetGrowth.restrictRows s w (X:=X) (fun _ t => t.1) (by rw [e]; omega : num D X+0=d)).len
  rw [Nat.zero_add] at v
  have keep (i) (a : S i) : X (y i) := by
    refine ⟨j i a,?_⟩
    rintro ⟨_,t,h,f⟩
    exact r _ _ a h f
  let B := fun i x => A i x ∧ compat P x (y i)
  have bnd : num Ω (sectionRows C X) ≤ b^q := by
    apply box l g o n v (A:=B)
    · intro i _
      obtain ⟨x,t,f⟩ := ban i
      have a := Mass.strict (g.all x) t (show ¬B i x from fun p => f p.2) (fun _ _ h => h.1)
      rw [u.sz] at a; omega
    · exact fun i t x h m => m.2 ⟨m.1,i,t,h.1⟩
    · exact fun _ _ _ h t => u.dis _ _ _ h.1 t.1
    intro T f i a
    obtain ⟨x,h,p⟩ := u.hits T f.1 i
    exact ⟨x,h,p,T,ok _ f.1,h,f.2 _ (keep i a)⟩
  have pay : k ≤ num Ω (sectionRows C X) :=
    (many o).mp (s.sup.rows X ⟨_,w,fun _ t => t.1⟩ (Nat.le_of_eq e))
  omega

theorem interaction (l : Ground L) (o : Ground Ω) (u : Groups D P C A b)
    (cl : ColorLayer.pairwise P) (ok : ∀ T, C T → maximal P T)
    (s : Node D C (FaceBlocks.nil V) (d+1) q k) (lo : b^q < k)
    (lim : limit D (d+1+q) P) (hb : 0 < b) (y : I → V)
    (live : ∀ i, used C (y i)) (out : ∀ i, ¬A i (y i))
    (ban : ∀ i, ∃ x, A i x ∧ ¬compat P x (y i)) :
    L.length*((b+1)^(d-3*(q*b))*k) ≤ num Ω C*(3*(q-1)) := by
  rw [← FaceBlocks.allSize (D:=L)]
  apply rectangle L Ω (FaceBlocks.full _) C (fun i W => W (y i))
  · intro i _
    apply FaceScarce.active hb o cl (C:=pin C (y i)) (fun _ t => ok _ t.1)
      (shrink s ⟨live i,fun t => t⟩) lo
    rw [plus s.sup.g _ (fun h => h),FaceBlocks.zero,show 0+1+(d+q)=d+1+q by omega]
    exact lim
  intro W t
  have a := touched l o u (fun _ t => (ok _ t).1) s lo y out ban t
  apply Nat.le_trans (Mass.mono L (Q:=fun i => W (y i)) (fun _ _ h => h.2))
  omega
end FaceTouch
