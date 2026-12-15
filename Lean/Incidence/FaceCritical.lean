import FaceDeficit
import NetRoute

namespace FaceCritical
open DeltaFamily FaceCount FaceProduct FaceBranch FaceDeficit FaceCube Mass Cone
variable {V : Type} {C P : Family V} {D : List V} {Z A W : SetOf V} {d s n : Nat}

theorem minimalIn {Z : SetOf V} (g : Ground D) (bad : ¬occurs C Z) :
    ∃ Y, sub Y Z ∧ minimal C Y := by
  by_cases t : ∀ x, Z x → occurs C (drop Z x)
  · exact ⟨Z,reflSub _,bad,t⟩
  obtain ⟨x,e⟩ := Classical.not_forall.mp t
  obtain ⟨j,b⟩ := Classical.not_imp.mp e
  obtain ⟨Y,l,u⟩ := minimalIn g b
  exact ⟨Y,fun _ i => (l _ i).1,u⟩
termination_by num D Z
decreasing_by
  have t : num D (drop Z x)+1 = num D Z := FrozenBound.minus g.nd _ _ (g.all x) j
  omega

theorem obstructionAt (g : Ground D) (her : hereditary P) (width : bounded D (d+2) P)
    (ok : ∀ T, C T → maximal P T) (w : C W) {v : V} (a : used C v) (b : ¬W v) :
    ∃ Z, minimal C Z ∧ Z v ∧ 2 ≤ num D Z ∧ num D Z ≤ d+2 := by
  have bad : ¬P (put W v) := fun p => b ((ok _ w).2 _ p (fun _ i => .inl i) _ (.inr rfl))
  obtain ⟨Y,l,i,t⟩ := width _ bad
  have miss : ¬occurs C Y := fun ⟨_,c,u⟩ => t (her _ _ u (ok _ c).1)
  obtain ⟨X,j,q⟩ := minimalIn g miss
  have x : X v := by
    apply Classical.byContradiction
    intro f
    exact q.1 ⟨_,w,fun _ r => (i _ (j _ r)).resolve_right (fun e => f (e ▸ r))⟩
  obtain ⟨T,c,o⟩ := a
  have z : ∃ u, X u ∧ u ≠ v := by
    apply Classical.byContradiction
    intro f
    exact q.1 ⟨T,c,fun u r => (show u=v from Classical.byContradiction
      fun e => f ⟨u,r,e⟩).symm ▸ o⟩
  obtain ⟨u,r,f⟩ := z
  have lo := Mass.one (g.all u) (show drop X v u from ⟨r,f⟩)
  have m : num D (drop X v)+1 = num D X := FrozenBound.minus g.nd _ _ (g.all v) x
  exact ⟨X,q,x,by omega,Nat.le_trans (Mass.mono D (fun _ _ => j _)) l⟩

theorem incidence (g : Ground D) (m : Many n C)
    (all : ∀ T, C T → num D T = s ∧ sub A T)
    (few : ∀ x, used C x → ¬Many 3 (fun T => C T ∧ ¬T x))
    (h : Nat) (size : num D (used C) = s+h) (pos : 0 < h) :
    n*h ≤ (s+h-num D A)*2 := by
  obtain ⟨w,p,e⟩ := m
  let Q := fun i (t : V × SetOf V) => t.2=w i ∧ used C t.1 ∧ ¬w i t.1
  have each (i) : Many h (Q i) := by
    have a := enumerate g (rest (used C) (w i))
    have t := splitSize D (A:=w i) (B:=used C) (fun _ b => ⟨_,p i,b⟩)
    rw [show num D (rest (used C) (w i)) = h by have := (all _ (p i)).1; omega] at a
    exact BlockTools.push (fun x => (x,w i)) (fun _ _ j => congrArg Prod.fst j)
      (fun _ j => ⟨rfl,j⟩) a
  have pairs := multiply (Q:=Q) pos each (fun _ _ _ a b => e _ _ (a.1.symm.trans b.1))
  by_cases no : n = 0
  · subst n; simp
  let L := MoonBound.inside D (rest (used C) A)
  have covers (x : V) : ∃ T : List (SetOf V), T.length ≤ 2 ∧
      ∀ Y, C Y → used C x → ¬Y x → Y ∈ T := by
    by_cases b : used C x
    · obtain ⟨T,l,j⟩ := shortlist (few x b)
      exact ⟨T,l,fun _ c _ u => j _ ⟨c,u⟩⟩
    exact ⟨[],by simp,fun _ _ t => (b t).elim⟩
  let F := fun x => (Classical.choose (covers x)).map (fun T => (x,T))
  have flat := NetRoute.flat (L:=L) (f:=F) (b:=2) (fun x _ => by
    simp only [F,List.length_map]
    exact (Classical.choose_spec (covers x)).1)
  have inc := BlockTools.bound (xs:=L.flatMap F) pairs (by
    rintro ⟨x,T⟩ ⟨i,j,u,v⟩
    change T = w i at j
    subst T
    exact List.mem_flatMap.mpr ⟨x,Mass.mem.mpr ⟨g.all _,u,fun y => v ((all _ (p i)).2 _ y)⟩,
      List.mem_map.mpr ⟨_,(Classical.choose_spec (covers x)).2 _ (p i) u v,rfl⟩⟩)
  let i : Fin n := ⟨0,by omega⟩
  have a := splitSize D (A:=A) (B:=used C) (fun _ b => ⟨_,p i,(all _ (p i)).2 _ b⟩)
  rw [show L.length=s+h-num D A by change num D (rest (used C) A)=_; omega] at flat
  exact Nat.le_trans inc flat

theorem rowLength (g : Ground D) (m : Many (n+2) C)
    (all : ∀ T, C T → num D T = s ∧ sub A T)
    (few : ∀ x, used C x → ¬Many 3 (fun T => C T ∧ ¬T x)) :
    num D A + n ≤ s := by
  obtain ⟨T,U,t,u,f⟩ := HubTruss.pair (BlockTools.weaken (by omega) m)
  let S := used C
  have i (Y) (p : C Y) : sub Y S := fun _ a => ⟨_,p,a⟩
  have sz : s < num D S := by
    have a := Mass.mono D (fun x _ => i _ t x)
    have b := (all _ t).1
    have c := (all _ u).1
    by_cases h : s < num D S
    · exact h
    exact (f ((same g (i _ t) (by omega)).trans (same g (i _ u) (by omega)).symm)).elim
  have ac : sub A S := comp (all _ t).2 (i _ t)
  have z := splitSize D ac
  by_cases eq : num D S = s+1
  · have inj : Many (n+2) (rest S A) := by
      apply mapMany (fun W x => C W ∧ S x ∧ ¬W x) _ _ m
      · intro W w
        obtain ⟨x,l,n⟩ := gap (D:=D) (A:=W) (B:=S) (by have := (all _ w).1; omega)
        exact ⟨x,⟨l,fun q => n ((all _ w).2 _ q)⟩,w,l,n⟩
      rintro W Y x ⟨w,l,n⟩ ⟨y,_,b⟩
      have q : num D (drop S x)+1 = num D S := FrozenBound.minus g.nd _ _ (g.all x) l
      have a (B) (e : C B) (h : ¬B x) : B = drop S x :=
        same g (fun _ p => ⟨i _ e _ p,fun j => h (j ▸ p)⟩) (by have := (all _ e).1; omega)
      exact (a _ w n).trans (a _ y b).symm
    have y : n+2 ≤ num D (rest S A) :=
      BlockTools.bound (xs:=MoonBound.inside D (rest S A)) inj
        (fun _ p => Mass.mem.mpr ⟨g.all _,p⟩)
    omega
  let h := num D S-s
  have y : num D S=s+h := by dsimp [h]; omega
  have a : 2 ≤ h := by omega
  have l := incidence g m all few h y (by omega)
  rw [Nat.add_mul] at l
  have b := Nat.mul_le_mul_left n a
  have := Mass.mono D (fun x _ => ac x)
  omega

theorem narrow (g : Ground D) (m : Many (2*(d+2)-1) C)
    (all : ∀ T, C T → num D T = s ∧ sub A T)
    (few : ∀ x, used C x → ¬Many 3 (fun T => C T ∧ ¬T x)) :
    num D A + (2*d+1) ≤ s := by
  rw [show 2*(d+2)-1=2*d+1+2 by omega] at m
  exact rowLength g m all few

theorem critical (g : Ground D) (her : hereditary P) (width : bounded D (d+2) P)
    (ok : ∀ W, C W → maximal P W) (support : supported D d C)
    (ne : ∃ T, C T) (all : ∀ T, C T → num D T = s ∧ sub A T) :
    Many (2*(d+2)) C ∨
    (Many (2*(d+2)-1) C ∧ num D A + (2*d+1) ≤ s) := by
  by_cases big : Many (2*(d+2)) C
  · exact .inl big
  right
  have anti : ∀ W U, C W → C U → sub W U → W=U :=
    fun _ _ p q u => antisym u ((ok _ p).2 _ (ok _ q).1 u)
  have localCount (W) (w : C W) (x) (u : used C x) (v : ¬W x) :
      Many (2*(d+2)-1) C ∧ Many (2*(d+2)-3) (fun T => C T ∧ T x) := by
    obtain ⟨Z,b,i,l,t⟩ := obstructionAt g her width ok w u v
    by_cases y : num D Z ≤ d+1
    · exact (big (manySmall g anti support b l y)).elim
    have f := atLimit g support b (by omega)
    exact ⟨f.1,f.2 x i⟩
  obtain ⟨T,t⟩ := ne
  have z : num D (fun _ : V => False)=0 := by simp [num,MoonBound.inside]
  have three := support (fun _ => False) ⟨_,t,fun _ i => i.elim⟩ (by omega)
  obtain ⟨W,U,⟨w,_⟩,⟨u,_⟩,f⟩ := HubTruss.pair (BlockTools.weaken (by decide : 2 ≤ 3) three)
  have ex : ∃ x, W x ∧ ¬U x := by
    apply Classical.byContradiction
    exact fun n => f (anti _ _ w u (fun _ p => Classical.byContradiction fun o => n ⟨_,p,o⟩))
  obtain ⟨x,i,j⟩ := ex
  have a := (localCount U u x ⟨_,w,i⟩ j).1
  refine ⟨a,narrow g a all ?_⟩
  intro y v m
  obtain ⟨R,_,⟨r,h⟩,_,_⟩ := HubTruss.pair (BlockTools.weaken (by decide : 2 ≤ 3) m)
  have q := (localCount R r y v h).2
  exact big (BlockTools.weaken (by omega : 2*(d+2) ≤ 2*(d+2)-3+3)
    (join q m (fun _ o b => b.2 o.2) (fun _ o => o.1) (fun _ o => o.1)))

end FaceCritical
