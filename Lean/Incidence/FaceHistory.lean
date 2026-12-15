import FaceLocal

/- Faces are vertex sets. Distinct times witnessing the same set
   never give more than one occurrence. -/
namespace FaceHistory
open DeltaFamily FaceCount FaceShadow FaceBranch FaceBarrier Incidence Cone Mass
variable {V : Type} {F H : Family V} {D : List V} {E W X : SetOf V}
  {L : List (Family V)} {r s k h : Nat}

def mix (H F : Family V) : Family V := fun X => H X ∨ F X

def promotion (D : List V) (r s k : Nat) (P Q : Family V) :=
  ∃ X, (faces P D r s).obj X ∧ live (faces Q D r s) k X ∧ ¬live (faces P D r s) k X

def born (P Q : Family V) := fun X => maximal Q X ∧ ¬P X

/-- One failed pair per previous occurrence. -/
theorem pin (d : Ground D) (e : sub E W)
    (history : ∀ G ∈ L, ColorLayer.pairwise G ∧ ¬G W) :
    ∃ A, sub E A ∧ sub A W ∧ num D A ≤ num D E + 2*L.length ∧
      ∀ G ∈ L, ∀ Y, sub A Y → ¬G Y := by
  induction L with
  | nil => exact ⟨E,reflSub _,e,by simp,by simp⟩
  | cons G L ih =>
    obtain ⟨A,a,w,n,m⟩ := ih (fun T t => history _ (List.mem_cons_of_mem _ t))
    obtain ⟨p,b⟩ := history G (by simp)
    have bad : ∃ x y, W x ∧ W y ∧ ¬FaceCube.compat G x y := by
      apply Classical.byContradiction
      exact fun f => b (p _ (fun x y i j => Classical.byContradiction fun q => f ⟨x,y,i,j,q⟩))
    obtain ⟨x,y,i,j,f⟩ := bad
    refine ⟨put (put A x) y,fun _ u => .inl (.inl (a _ u)),?_,?_,?_⟩
    · rintro z ((t|rfl)|rfl)
      · exact w _ t
      · exact i
      exact j
    · have := FaceDyadic.insertBound d A x
      have := FaceDyadic.insertBound d (put A x) y
      rw [List.length_cons]
      omega
    intro T t Y u b
    rcases List.mem_cons.mp t with eq|l
    · subst T
      exact f ⟨_,b,u _ (.inl (.inr rfl)),u _ (.inr rfl)⟩
    exact m _ l Y (fun _ v => u _ (.inl (.inl v))) b

/-- H collects the other times. L need only list the times in which
    the edited pair occurs. F is the edited snapshot after insertion. -/
theorem sectionOfPromotion (d : Ground D) (f : hereditary F) (a : hereditary H)
    (slices : ∀ G ∈ L, ColorLayer.pairwise G)
    (covers : ∀ Y, sub E Y → (H Y ↔ ∃ G ∈ L, G Y))
    (g : promotion D r s k (mix H (old F E)) (mix H F)) :
    ∃ A, sub E A ∧ num D A ≤ num D E + 2*L.length ∧ feasible D A r s k F ∧
      ∀ Y, birth F A Y → born (mix H (old F E)) (mix H F) Y := by
  have ext : Extends (faces (mix H (old F E)) D r s) (faces (mix H F) D r s) := by
    refine ⟨fun _ p => ⟨p.1.imp_right And.left,p.2⟩,
      fun _ p => ⟨p.1.imp_right And.left,p.2⟩,fun _ _ _ => Iff.rfl,?_⟩
    intro Y t X b
    refine ⟨?_,b.1⟩
    exact t.1.imp (a _ _ b.2) (fun q => ⟨f _ _ b.2 q.1,fun u => q.2 (comp u b.2)⟩)
  obtain ⟨_,W,_,_,new,b⟩ := (boundary ext).mp g
  have nh : ¬H W := fun p => new ⟨.inl p,b.1.2⟩
  have w := b.1.1.resolve_left nh
  have e : sub E W := Classical.byContradiction fun q => new ⟨.inr ⟨w,q⟩,b.1.2⟩
  obtain ⟨A,i,u,n,t⟩ := pin (L:=L) d e (fun G l =>
    ⟨slices _ l,fun p => nh ((covers W e).mpr ⟨G,l,p⟩)⟩)
  have avoid (Y) (m : sub A Y) : ¬H Y := by
    intro p
    obtain ⟨G,l,o⟩ := (covers Y (comp i m)).mp p
    exact t G l Y m o
  refine ⟨A,i,n,?_,?_⟩
  · let C := fun T => sub A T ∧ active (mix H F) D r s k T
    refine ⟨C,⟨W,u,b.1.1,b.1.2,fun _ j l => b.2.2 _ ⟨j,l⟩⟩,
      fun Y p => ⟨p.1,p.2.1.resolve_left (avoid _ p.1),p.2.2.1⟩,?_⟩
    intro T p X j l v
    exact BlockTools.mono (fun _ y => ⟨⟨comp j y.1,y.2⟩,y.1⟩) (extensions (p.2.2.2 _ v l))
  intro Y m
  obtain ⟨p,l⟩ := birthIff.mp m
  exact ⟨⟨.inr p.1,fun B o z => p.2 _ (o.resolve_left (avoid _ (comp l z))) z⟩,
    fun o => o.elim (avoid _ l) (fun j => j.2 (comp i l))⟩

/-- Pin extra points of a surviving row to reach the worst-case width.
    Every graph lower bound at that exact width now transfers. -/
theorem atWidth (d : Ground D) (f : hereditary F) (a : hereditary H)
    (slices : ∀ G ∈ L, ColorLayer.pairwise G)
    (covers : ∀ Y, sub E Y → (H Y ↔ ∃ G ∈ L, G Y))
    {w : Nat} (le : num D E + 2*L.length ≤ w) (ws : w ≤ s)
    (g : promotion D r s k (mix H (old F E)) (mix H F)) :
    ∃ B, num D B = w ∧ feasible D B r s k F ∧
      ∀ Y, birth F B Y → born (mix H (old F E)) (mix H F) Y := by
  obtain ⟨A,_,b,⟨C,⟨T,c⟩,ok,t⟩,j⟩ := sectionOfPromotion d f a slices covers g
  obtain ⟨B,u,v,n⟩ := fill (r:=w) d (ok _ c).1 (by omega) ((ok _ c).2.2.symm ▸ ws)
  refine ⟨B,n,⟨fun Y => C Y ∧ sub B Y,⟨T,c,v⟩,?_,?_⟩,?_⟩
  · exact fun _ y => ⟨y.2,(ok _ y.1).2⟩
  · intro W z X l m e
    exact BlockTools.mono (fun _ y => ⟨⟨y.1,comp l y.2⟩,y.2⟩)
      (t W z.1 X (comp u l) m e)
  intro Y z
  obtain ⟨p,l⟩ := birthIff.mp z
  exact j Y (birthIff.mpr ⟨p,comp u l⟩)

theorem lower (d : Ground D) (f : hereditary F) (a : hereditary H)
    (slices : ∀ G ∈ L, ColorLayer.pairwise G)
    (covers : ∀ Y, sub E Y → (H Y ↔ ∃ G ∈ L, G Y))
    (cl : ColorLayer.pairwise F) (cap : top F D s) (rs : r ≤ s)
    (k2 : 2 ≤ k) (lo : 2^h < k) (le : num D E + 2*L.length ≤ r)
    (g : promotion D r s k (mix H (old F E)) (mix H F)) :
    Many (FaceDyadic.lower k (h+1) (r-(num D E+2*L.length)))
      (born (mix H (old F E)) (mix H F)) := by
  obtain ⟨A,b,p,j⟩ := atWidth d f a slices covers (Nat.le_refl _) (Nat.le_trans le rs) g
  have y := FaceLocal.dyadic d cl f cap rs k2 lo (by omega) p
  rw [b] at y
  exact BlockTools.mono j y

/-- An old snapshot omits one pair of each closed site. Any aggregate
    face meets the omitted pairs of at most one site. -/
theorem masking {I T : Type} (record : I → SetOf V) (hole : I → T → SetOf V)
    (time : T) (cover : ∀ i x, record i x ↔ ∃ t, hole i t x)
    (separate : ∀ Y, F Y → ∀ i j t u, sub (hole i t) Y → sub (hole j u) Y → i = j)
    (absent : I → T → Prop) :
    (∃ t, F X ∧ ∀ i, absent i t → ¬sub (hole i t) X) ↔
      F X ∧ ∀ i, (∀ t, absent i t) → ¬sub (record i) X := by
  constructor
  · rintro ⟨t,p,b⟩
    exact ⟨p,fun i c e => b i (c t) (fun _ u => e _ ((cover _ _).mpr ⟨t,u⟩))⟩
  rintro ⟨p,b⟩
  by_cases h : ∃ i, absent i time ∧ sub (hole i time) X
  · obtain ⟨i,_,e⟩ := h
    have y : ∃ t, absent i t → ¬sub (hole i t) X := by
      apply Classical.byContradiction
      intro no
      apply b i
      · exact fun t => Classical.byContradiction fun f => no ⟨t,fun j => (f j).elim⟩
      intro x a
      obtain ⟨t,j⟩ := (cover _ _).mp a
      exact Classical.byContradiction fun q => no ⟨t,fun _ m => q (m _ j)⟩
    obtain ⟨t,u⟩ := y
    refine ⟨t,p,?_⟩
    intro j a l
    have eq := separate X p i j time t e l
    subst j
    exact u a l
  exact ⟨time,p,fun i c l => h ⟨i,c,l⟩⟩
end FaceHistory
