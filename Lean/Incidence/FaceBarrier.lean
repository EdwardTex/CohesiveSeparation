import FaceCount

namespace FaceBarrier
open DeltaFamily FaceCount Mass Incidence
open scoped Classical
variable {V : Type} {D : List V} {P : Family V} {r s k : Nat}
  {E X W F : SetOf V} {L : List (SetOf V)}

def faces (P : Family V) (D : List V) (r s : Nat) : Graph (SetOf V) (SetOf V) :=
  ⟨fun X => P X ∧ num D X = r, fun W => P W ∧ num D W = s,
   fun X W => num D X = r ∧ sub X W⟩

theorem extension (h : hereditary P) :
    Extends (faces (old P E) D r s) (faces P D r s) :=
  ⟨fun _ q => ⟨q.1.1,q.2⟩,fun _ q => ⟨q.1.1,q.2⟩,fun _ _ _ => Iff.rfl,
   fun _ q _ a => ⟨⟨h _ _ a.2 q.1.1,fun t => q.1.2 (comp t a.2)⟩,a.1⟩⟩

theorem block (h : hereditary P) (d : Ground D) (p : P F)
    (m : sub X F) (n : num D X = r) (c : room D s k F X) :
    live (faces P D r s) k X := by
  refine ⟨fun Y => sub Y F ∧ num D Y = r,?_,m,n⟩
  rintro Y ⟨a,b⟩
  refine ⟨⟨h _ _ a p,b⟩,BlockTools.mono ?_ (transport d m a (n.trans b.symm) (Nat.le_refl _) c)⟩
  exact fun U t => ⟨⟨h _ _ t.2.1 p,t.2.2⟩,⟨b,t.1⟩,fun _ q => ⟨comp q.2 t.2.1,q.1⟩⟩

/- Choose one point missed by each competing facet. -/
theorem hit (d : Ground D) (e : sub E W) (L : List (SetOf V)) :
    ∃ A, sub E A ∧ sub A W ∧ num D A ≤ num D E + L.length ∧
      ∀ F ∈ L, sub A F → sub W F := by
  induction L with
  | nil => exact ⟨E,reflSub _,e,Nat.le_refl _,by simp⟩
  | cons F L ih =>
    obtain ⟨A,i,j,b,u⟩ := ih
    by_cases t : sub W F
    · exact ⟨A,i,j,by simp; omega,fun T m q =>
        (List.mem_cons.mp m).elim (fun g => g.symm ▸ t) (fun g => u T g q)⟩
    have v : ∃ x, W x ∧ ¬ F x := Classical.byContradiction fun n =>
      t (fun z p => Classical.byContradiction fun f => n ⟨z,p,f⟩)
    obtain ⟨x,p,f⟩ := v
    refine ⟨DeltaFamily.put A x,fun z q => .inl (i z q),
      fun z q => q.elim (j z) (fun a => a.symm ▸ p),?_,?_⟩
    · have a := Mass.union D (P:=DeltaFamily.put A x) (Q:=A) (R:=fun z => z=x) (fun _ _ q => q)
      have := Mass.solo (P:=fun z => z=x) d.nd (x:=x) (fun _ _ q => q)
      simp only [List.length_cons]; omega
    · intro T m q
      rcases List.mem_cons.mp m with rfl|a
      · exact (f (q _ (.inr rfl))).elim
      · exact u T a (fun z l => q _ (.inl l))

def separates (P : Family V) (D : List V) (E : SetOf V) (r s : Nat) :=
  ∀ W, P W → num D W = s → sub E W →
    ∃ X, sub E X ∧ sub X W ∧ num D X = r ∧ ∀ F, birth P E F → sub X F → sub W F

theorem small (h : hereditary P) (d : Ground D) (rs : r ≤ s)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (budget : num D E + L.length ≤ r + 1) :
    separates P D E r s := by
  intro W p n e
  obtain ⟨m,i⟩ := NetDelta.complete h d.all p
  have a := (cover _).mp (birthIff.mpr ⟨m,comp e i⟩)
  obtain ⟨A,j,t,b,u⟩ := hit d e (L.erase (PrefixEnum.greedy P D W)) -- choose a containing facet
  have l := List.length_erase_of_mem a
  have z := List.length_pos_of_mem a
  obtain ⟨X,q,f,g⟩ := fill d t (r:=r) (by omega) (by omega)
  refine ⟨X,comp j q,f,g,?_⟩
  intro F y x
  by_cases v : F = PrefixEnum.greedy P D W
  · exact v.symm ▸ i
  exact u F ((List.mem_erase_of_ne v).mpr ((cover _).mp y)) (comp q x)

def active (P : Family V) (D : List V) (r s k : Nat) (W : SetOf V) :=
  P W ∧ num D W = s ∧ ∀ X, num D X = r → sub X W → live (faces P D r s) k X

/- Minimize the number of containing facets, allowing only moves
   that preserve containment of the initial witness. -/
theorem descend (h : hereditary P) (d : Ground D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates P D E r s)
    {W : SetOf V} (a : active P D r s k W) (e : sub E W) :
    ∃ F X, birth P E F ∧ sub W F ∧ sub X F ∧ num D X = r ∧ room D s k F X := by
  obtain ⟨X,b,c,n,t⟩ := sep W a.1 a.2.1 e
  obtain ⟨m,i⟩ := NetDelta.complete h d.all a.1
  let F := PrefixEnum.greedy P D W
  have y : birth P E F := birthIff.mpr ⟨m,comp e i⟩
  by_cases g : ∀ U, usable (faces P D r s) (live (faces P D r s) k) X U → sub U F
  · refine ⟨F,X,y,i,comp c i,n,BlockTools.mono ?_ (greatest _ (a.2.2 X n c)).2⟩
    exact fun U u => ⟨u.2.1.2,g U u,u.1.2⟩
  have bad : ∃ U, usable (faces P D r s) (live (faces P D r s) k) X U ∧ ¬sub U F :=
    Classical.byContradiction fun no => g fun U u => Classical.byContradiction fun z => no ⟨U,u,z⟩
  obtain ⟨U,u,f⟩ := bad
  have dec : num L (sub U) + 1 ≤ num L (sub W) :=
    Mass.strict ((cover F).mp y) i f (fun T z l => t T ((cover T).mpr z) (comp u.2.1.2 l))
  have v : active P D r s k U :=
    ⟨u.1.1,u.1.2,fun _ l j => u.2.2 _ ⟨l,j⟩⟩
  obtain ⟨T,Y,o,w,j,l,p⟩ := descend h d cover sep v (comp b u.2.1.2)
  exact ⟨T,Y,o,t T o (comp u.2.1.2 w),j,l,p⟩
termination_by num L (sub W)

theorem fresh (h : hereditary P) (d : Ground D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates P D E r s)
    (m : sub E X) (n : num D X = r) (pos : 0 < k) :
    live (faces P D r s) k X ↔ ∃ F, birth P E F ∧ sub X F ∧ room D s k F X := by
  constructor
  · intro l
    obtain ⟨f,p,_⟩ := (greatest _ l).2
    have u := p ⟨0,pos⟩
    have a : active P D r s k (f ⟨0,pos⟩) :=
      ⟨u.1.1,u.1.2,fun _ q b => u.2.2 _ ⟨q,b⟩⟩
    obtain ⟨T,Y,o,w,j,t,b⟩ := descend h d cover sep a (comp m u.2.1.2)
    have z := comp u.2.1.2 w
    exact ⟨T,o,z,transport d j z (t.trans n.symm) (Nat.le_refl _) b⟩
  · rintro ⟨T,o,w,b⟩
    exact block h d o.1.1 w n b

theorem backup (h : hereditary P) (d : Ground D)
    (safe : ∀ T, ¬loss P E T) (o : birth P E F) (u : sub X F) (b : ¬sub E X) :
    ∃ B, old P E B ∧ sub X B ∧ num D F ≤ num D B := by
  obtain ⟨x,p,q⟩ : ∃ x, E x ∧ ¬X x := Classical.byContradiction fun no =>
    b (fun z e => Classical.byContradiction fun f => no ⟨z,e,f⟩)
  have l : old P E (drop F x) :=
    ⟨h _ _ (fun _ m => m.1) o.1.1,fun e => (e x p).2 rfl⟩
  have n : ¬maximal (old P E) (drop F x) :=
    fun t => safe _ ((lossIff h).mpr ⟨t,F,x,o,p,rfl⟩)
  obtain ⟨B,v,w,y⟩ : ∃ B, old P E B ∧ sub (drop F x) B ∧ ¬sub B (drop F x) :=
    Classical.byContradiction fun no =>
      n ⟨l,fun T g c => Classical.byContradiction fun z => no ⟨T,g,c,z⟩⟩
  obtain ⟨z,a,f⟩ : ∃ z, B z ∧ ¬drop F x z := Classical.byContradiction fun no =>
    y (fun i j => Classical.byContradiction fun t => no ⟨i,j,t⟩)
  refine ⟨B,v,fun i j => w _ ⟨u _ j,fun e => q (e ▸ j)⟩,?_⟩
  have e : num D (drop F x) + 1 = num D F :=
    FrozenBound.minus d.nd _ _ (d.all x) ((birthIff.mp o).2 x p)
  rw [←e]
  exact Mass.strict (d.all z) a f (fun _ _ => w _)

theorem frozen (h : hereditary P) (d : Ground D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates P D E r s)
    (safe : ∀ T, ¬loss P E T) (o : old P E X) (n : num D X = r) :
    live (faces P D r s) k X ↔ live (faces (old P E) D r s) k X := by
  refine ⟨fun l => Classical.byContradiction fun t => ?_,Incidence.lift (extension h)⟩
  obtain ⟨Y,U,b,z,j,u⟩ := (boundary (k:=k) (extension (E:=E) (D:=D) (r:=r) (s:=s) h)).mp
    ⟨X,⟨o,n⟩,l,t⟩
  have a : active P D r s k U := ⟨u.1.1,u.1.2,fun _ q i => u.2.2 _ ⟨q,i⟩⟩
  have e : sub E U := Classical.byContradiction fun f => j ⟨⟨u.1.1,f⟩,u.1.2⟩
  obtain ⟨T,R,g,w,i,v,c⟩ := descend h d cover sep a e
  obtain ⟨B,p,m,rw⟩ := backup h d safe g (comp u.2.1.2 w) b.1.2
  have her : hereditary (old P E) :=
    fun _ _ f q => ⟨h _ _ f q.1,fun y => q.2 (comp y f)⟩
  exact z (block her d p m b.2 (transport d i m (v.trans b.2.symm) rw c))

/-- Arbitrary hereditary host, one relaxed prohibition. All levels. -/
theorem barrier (h : hereditary P) (d : Ground D) (rs : r ≤ s)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (budget : num D E + L.length ≤ r + 1)
    (safe : ∀ T, ¬loss P E T) (o : old P E X) (n : num D X = r) :
    live (faces P D r s) k X ↔ live (faces (old P E) D r s) k X :=
  frozen h d cover (small h d rs cover budget) safe o n
end FaceBarrier
