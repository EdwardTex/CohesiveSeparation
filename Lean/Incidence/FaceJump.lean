import FaceSlope

namespace FaceJump
open DeltaFamily FaceCount FaceProduct FaceBranch FaceDeficit FaceRows FaceCritical FaceSlope FaceLink Cone
open FaceCube (used join)
open Mass (num)
variable {V : Type} {D : List V} {C F P : Family V} {E Z : SetOf V}
  {d k n q w : Nat}

theorem unpack (g : Ground D) (l : limit D (d+q) F) (hk : 2 ≤ k)
    (c : cert D d (d+q) k F) :
    ∃ C, Supported D C d k ∧ ∀ W, C W → maximal F W ∧ num D W=d+q := by
  obtain ⟨C,a,u,t⟩ := c
  have ok (W) (i : C W) := cap g l W (u _ i).1 (u _ i).2
  refine ⟨C,⟨g,hk,a,fun _ _ p b s => antisym s ((ok _ p).2 _ (u _ b).1 s),?_⟩,
    fun _ i => ⟨ok _ i,(u _ i).2⟩⟩
  rintro X ⟨W,p,i⟩ h
  obtain ⟨Y,j,b,r⟩ := fill g i h (by rw [(u _ p).2]; omega)
  exact BlockTools.mono (fun _ f => ⟨f.1,fun _ a => f.2 _ (j _ a)⟩) (t _ p _ b r)

theorem cover (s : Supported D C d k) (m : Many n C) (t : minimal C Z)
    (l : 2 ≤ num D Z) (few : ∀ x, used C x → ¬Many 3 (fun T => C T ∧ ¬T x)) :
    n ≤ num D Z * 2 := by
  let L := MoonBound.inside D Z
  have pick (x) : ∃ R : List (SetOf V), R.length ≤ 2 ∧ ∀ T, C T → Z x → ¬T x → T ∈ R := by
    by_cases b : Z x
    · obtain ⟨R,a,i⟩ := shortlist (few x (point s.g t l b))
      exact ⟨R,a,fun _ c _ j => i _ ⟨c,j⟩⟩
    exact ⟨[],by simp,fun _ _ i => (b i).elim⟩
  let f := fun x => Classical.choose (pick x)
  apply Nat.le_trans _ (NetRoute.flat (L:=L) (f:=f) (b:=2) (fun x _ => (Classical.choose_spec (pick x)).1))
  apply BlockTools.bound m
  intro W u
  apply Classical.byContradiction
  intro no
  exact t.1 ⟨W,u,fun x i => Classical.byContradiction fun j => no
    (List.mem_flatMap.mpr ⟨x,Mass.mem.mpr ⟨s.g.all _,i⟩,(Classical.choose_spec (pick x)).2 W u i j⟩)⟩

theorem structureAt (g : Ground D) (her : hereditary F) (l : limit D (d+q) F)
    (h : bounded D w F) (hw : 2 ≤ w) (lt : w < d+k) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (c : cert D d (d+q) k F) :
    Many (2*d+k) (maximal F) ∧
    (Many (2*d+k+1) (maximal F) ∨
      (2*d+k ≤ 2*w ∧ d+k-2 ≤ q ∧ Supported D (maximal F) d k ∧
        ∀ x, used (maximal F) x → ¬Many 3 (fun T => maximal F T ∧ ¬T x))) := by
  obtain ⟨C,s,o⟩ := unpack g l (by omega) c
  have ok := fun W u => (o W u).1
  rw [show w=w-2+2 by omega] at h
  obtain ⟨T,U,a,b,ne⟩ := HubTruss.pair (BlockTools.weaken (by omega) (basic s))
  have ex : ∃ x, T x ∧ ¬U x := by
    apply Classical.byContradiction
    exact fun n => ne (s.anti _ _ a b (fun _ p => Classical.byContradiction fun f => n ⟨_,p,f⟩))
  obtain ⟨x,i,j⟩ := ex
  obtain ⟨Z,t,_,lo,hi⟩ := obstructionAt g her h ok b ⟨_,a,i⟩ j
  have m := doubled s t lo (by omega)
  refine ⟨BlockTools.mono ok m,?_⟩
  by_cases over : Many (2*d+k+1) (maximal F)
  · exact .inl over
  have big : ¬Many (2*d+k+1) C := fun t => over (BlockTools.mono ok t)
  have eq : C = maximal F := by
    refine antisym ok ?_
    intro W t
    apply Classical.byContradiction
    intro no
    exact over (BlockTools.mono (fun _ h => h.elim (fun e => e.symm ▸ t) (ok _))
      (BlockTools.addOne W m no))
  have few (y) (u : used C y) : ¬Many 3 (fun W => C W ∧ ¬W y) := by
    intro three
    obtain ⟨W,_,⟨r,f⟩,_,_⟩ := HubTruss.pair (BlockTools.weaken (by decide : 2 ≤ 3) three)
    obtain ⟨Y,z,v,e,p⟩ := obstructionAt g her h ok r u f
    by_cases sm : num D Y ≤ d+1
    · exact big (BlockTools.weaken (by omega) (small s z e sm))
    cases d with
    | zero => omega
    | succ d =>
      have eq := minus g v
      have many := doubled (descend s u) (dropMinimal z v) (by omega) (by omega)
      exact big (BlockTools.weaken (by omega : 2*(d+1)+k+1 ≤ 2*d+k+3)
        (join many three (fun _ q b => b.2 q.2) (fun _ q => q.1) (fun _ q => q.1)))
  have cw := cover s m t lo few
  have len := rowLength (A:=fun _ => False) (n:=2*d+k-2) g (BlockTools.weaken (by omega) m)
    (fun _ i => ⟨(o _ i).2,fun _ a => a.elim⟩) few
  rw [← eq]
  exact .inr ⟨by omega,by omega,s,few⟩

theorem jump (g : Ground D) (her : hereditary F) (l : limit D (d+q) F)
    (h : bounded D w F) (hw : 2 ≤ w) (lt : w < d+k) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (c : cert D d (d+q) k F) :
    Many (2*d+k) (maximal F) ∧
    (Many (2*d+k+1) (maximal F) ∨ (2*d+k ≤ 2*w ∧ d+k-2 ≤ q)) := by
  obtain ⟨m,r⟩ := structureAt g her l h hw lt hd hk c
  exact ⟨m,r.imp_right (fun t => ⟨t.1,t.2.1⟩)⟩

theorem promotion (g : Ground D) (her : hereditary P) (l : limit D (d+q) (link P E))
    (h : bounded D w (link P E)) (hw : 2 ≤ w) (lt : w < d+k) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (c : gain P D E (num D E+d) (num D E+(d+q)) k) :
    Many (2*d+k) (birth P E) ∧
    (Many (2*d+k+1) (birth P E) ∨ (2*d+k ≤ 2*w ∧ d+k-2 ≤ q)) := by
  rw [count,count]
  exact jump g (down her) l h hw lt hd hk (certificate.mp (extract her c))
end FaceJump
