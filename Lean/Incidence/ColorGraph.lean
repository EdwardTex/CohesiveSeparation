import ColorEdit

namespace ColorLayer
open DeltaFamily ColorCount Mass
open scoped Classical
variable {V I J : Type} {P : Family V} {E X W : SetOf V}
  {M : Model V I J} {L : List (SetOf V)} {j : J} {q : Nat}

def pairwise (P : Family V) :=
  ∀ A, (∀ x y, A x → A y → ∃ F, P F ∧ F x ∧ F y) → P A

def slack (M : Model V I J) (E : SetOf V) (q : Nat) :=
  ∀ j i, M.r i < M.s j i → size M.D M.c E i + q ≤ M.r i

/-- If a live new object has no adequate facet, every point used by
    any of its live witnesses occurs in at least q+1 born facets. -/
theorem popular (h : hereditary P) (d : FaceCount.Ground M.D)
    (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (n : obj M X) (e : sub E X) (bad : ¬seed M P E X)
    (a : active M P (live M P) j W) (x : sub X W) {z : V} (p : W z) :
    q < num L (fun F => F z) := by
  apply Classical.byContradiction
  intro t
  let A := DeltaFamily.put E z
  let T := MoonBound.inside L (fun F => F z)
  have ct : ∀ F, birth P A F ↔ F ∈ T := by
    intro F
    unfold T
    rw [Mass.mem,←cover,birthIff,birthIff]
    exact ⟨fun u => ⟨⟨u.1,fun _ g => u.2 _ (.inl g)⟩,u.2 _ (.inr rfl)⟩,
      fun u => ⟨u.1.1,fun v g => g.elim (u.1.2 _) (fun r => r.symm ▸ u.2)⟩⟩
  have b : budget M A T.length := by
    intro l i y
    have u := low l i y
    have bound : T.length ≤ q := Nat.le_of_not_gt t
    have f : size M.D M.c A i ≤ size M.D M.c E i + num M.D (fun v => v = z) :=
      Mass.union M.D (fun _ _ g => g.1.imp_left (fun v => ⟨v,g.2⟩))
    have := Mass.solo (P:=fun v => v=z) d.nd (x:=z) (fun _ _ g => g)
    omega
  have m : sub A W := fun v g => g.elim (comp e x _) (fun r => r.symm ▸ p)
  obtain ⟨_,F,o,i,c⟩ := incident h d ct (small d h rs ct b) a m n x
  exact bad ⟨n,F,(cover _).mpr (Mass.mem.mp ((ct F).mp o)).1,i,c⟩

/-- Each non-face has an obstruction of at most p vertices.
    The list may repeat vertices. The application uses missing p-edges. -/
def rankAtMost (P : Family V) (p : Nat) :=
  ∀ A, ¬ P A → ∃ Z : List V, Z.length ≤ p ∧ (∀ z ∈ Z, A z) ∧
    ∀ F, P F → ∃ z ∈ Z, ¬F z

theorem obstruction (faces : ∀ F ∈ L, P F) {p : Nat} (rank : rankAtMost P p)
    {U : SetOf V} (nonempty : P U) {A : SetOf V} (bad : ¬P A) (freq : ∀ z, A z → q < num L (fun F => F z)) :
    p*(q+1) ≤ (p-1)*L.length := by
  obtain ⟨Z,t,u,f⟩ := rank A bad
  obtain ⟨z,m,_⟩ := f _ nonempty
  have n : 1 ≤ p := Nat.le_trans (List.length_pos_of_mem m) t
  have lo : q+1 ≤ L.length := Nat.le_trans (freq z (u z m)) (maxMass _ _)
  have cover := massCover L Z (fun _ => True) (fun z F => ¬F z)
    (fun F m _ => f F (faces F m)) (k:=L.length-(q+1)) (by
      intro z m
      have a := freq z (u z m)
      have b : num L (fun F => F z) + num L (fun F => True ∧ ¬ F z) ≤ num L (fun _ => True) :=
        Mass.disj L (fun _ _ r s => s.2 r) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      rw [fullMass _ (fun _ _ => trivial)] at b
      change num L (fun F => True ∧ ¬ F z) ≤ L.length-(q+1)
      omega)
  rw [fullMass _ (fun _ _ => trivial)] at cover
  have bound := Nat.le_trans cover (Nat.mul_le_mul_right _ t)
  rw [Nat.mul_sub] at bound
  rw [Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right L.length n
  simp only [Nat.one_mul] at this
  omega

theorem rankFresh (h : hereditary P) (d : FaceCount.Ground M.D)
    {p : Nat} (rank : rankAtMost P p) (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (few : (p-1)*L.length < p*(q+1)) (e : sub E X) :
    live M P X ↔ seed M P E X := by
  refine ⟨fun l => Classical.byContradiction fun bad => ?_,forced d h⟩
  obtain ⟨a,n,g⟩ := greatest X l
  let A := fun z => X z ∨ ∃ j W, sub X W ∧ active M P (live M P) j W ∧ W z
  have wide : P A := by
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_lt few
    apply obstruction (fun F m => ((cover F).mpr m).1.1) rank a no
    rintro z (r|⟨j,W,x,s,w⟩)
    · by_cases y : ∃ j W, sub X W ∧ active M P (live M P) j W
      · obtain ⟨j,W,x,s⟩ := y
        exact popular h d cover rs low n e bad s x (x z r)
      exact (no (h A X (by
        rintro v (b|⟨j,W,x,s,_⟩)
        · exact b
        exact (y ⟨j,W,x,s⟩).elim) a)).elim
    exact popular h d cover rs low n e bad s x w
  obtain ⟨m,i⟩ := NetDelta.complete h d.all wide
  have x : sub X (PrefixEnum.greedy P M.D A) := fun _ v => i _ (.inl v)
  refine bad ⟨n,_,birthIff.mpr ⟨m,comp e x⟩,x,fun j => BlockTools.mono ?_ (g j)⟩
  intro W v
  exact ⟨v.1,fun _ u => i _ (.inr ⟨j,W,v.1,v.2,u⟩),v.2.2.1⟩

theorem rankTwo (pair : pairwise P) : rankAtMost P 2 := by
  intro A bad
  apply Classical.byContradiction
  intro no
  apply bad
  apply pair
  intro x y a b
  apply Classical.byContradiction
  intro c
  apply no
  refine ⟨[x,y],Nat.le_refl _,?_,?_⟩
  · intro z m
    rcases List.mem_cons.mp m with rfl|t
    · exact a
    simpa only [List.mem_singleton.mp t] using b
  intro F h
  by_cases p : F x
  · exact ⟨y,by simp,fun q => c ⟨F,h,p,q⟩⟩
  exact ⟨x,by simp,p⟩

theorem graphFresh (h : hereditary P) (d : FaceCount.Ground M.D)
    (pair : pairwise P) (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (few : L.length < 2*(q+1)) (e : sub E X) :
    live M P X ↔ seed M P E X := by
  exact rankFresh h d (rankTwo pair) cover rs low (by simpa using few) e

def touched (c : V → I) (E : SetOf V) (i : I) := ∃ x, E x ∧ c x = i

def editedBudget (M : Model V I J) (E : SetOf V) (b : Nat) :=
  ∀ j i, M.r i < M.s j i → touched M.c E i → size M.D M.c E i + b ≤ M.r i + 1

/-- Retain X on untouched types. Only the edited types have to pay
    for excluding competitors. -/
theorem replaceEdited (h : hereditary P) (d : FaceCount.Ground M.D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (low : editedBudget M E L.length)
    (rs : ∀ j i, M.r i ≤ M.s j i) (a : P W) (w : wit M j W)
    (e : sub E W) (x : sub X W) (n : obj M X) :
    ∃ Y, sub E Y ∧ sub Y W ∧ obj M Y ∧ ∀ F, birth P E F → sub Y F → sub X F := by
  let U := fun z => W z ∧ (touched M.c E (M.c z) ∨ X z)
  have eu : sub E U := fun z p => ⟨e z p,.inl ⟨z,p,rfl⟩⟩
  obtain ⟨m,i⟩ := NetDelta.complete h d.all a
  have b := (cover _).mp (birthIff.mpr ⟨m,comp e i⟩)
  obtain ⟨A,o,t,f,g⟩ := FaceBarrier.hit d eu (L.erase (PrefixEnum.greedy P M.D W))
  let B := fun z => A z ∨ (X z ∧ ¬touched M.c E (M.c z))
  have bw : sub B W := fun z p => p.elim (fun u => (t z u).1) (fun u => x z u.1)
  have bound : ∀ v, size M.D M.c B v ≤ M.r v := by
    intro v
    by_cases touch : touched M.c E v
    · have ba : sub (part M.c B v) (part M.c A v) := by
        rintro z ⟨p|p,q⟩
        · exact ⟨p,q⟩
        exact (p.2 (q.symm ▸ touch)).elim
      by_cases u : M.r v < M.s j v
      · have c := low j v u touch
        have l := List.length_erase_of_mem b
        have z := List.length_pos_of_mem b
        have r := FaceCount.splitSize M.D o
        have y : size M.D M.c (FaceCount.rest A E) v ≤ num M.D (FaceCount.rest A E) :=
          Mass.mono _ (fun _ _ u => u.1)
        apply Nat.le_trans (show size M.D M.c B v ≤ size M.D M.c A v from
          Mass.mono _ (fun _ _ => ba _))
        rw [ColorCount.split M.D M.c o]
        omega
      exact Nat.le_trans (less (D:=M.D) (c:=M.c) bw v) (by
        rw [show size M.D M.c W v = M.s j v from w v]; omega)
    rw [←n v]
    apply Mass.mono
    rintro z _ ⟨p|p,q⟩
    · exact ⟨(t z p).2.resolve_left (by rw [q]; exact touch),q⟩
    exact ⟨p.1,q⟩
  obtain ⟨Y,u,v,r⟩ := complete d bw bound
    (fun k => Nat.le_trans (rs j k) (Nat.le_of_eq (w k).symm))
  refine ⟨Y,fun z p => u z (.inl (o z p)),v,r,?_⟩
  intro F y z
  by_cases f : F = PrefixEnum.greedy P M.D W
  · exact f.symm ▸ comp x i
  have t := g F ((List.mem_erase_of_ne f).mpr ((cover _).mp y))
    (fun _ p => z _ (u _ (.inl p)))
  exact fun _ p => t _ ⟨x _ p,.inr p⟩

theorem rankRule (h : hereditary P) (d : FaceCount.Ground M.D)
    {p : Nat} (rank : rankAtMost P p) (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (few : (p-1)*L.length < p*(q+1)) (cost : editedBudget M E L.length) :
    direct M P E := by
  intro j W X a e n x
  obtain ⟨Y,o,t,v,f⟩ := replaceEdited h d cover cost rs a.1 a.2.1 e x n
  obtain ⟨_,F,b,i,c⟩ := (rankFresh h d rank cover rs low few o).mp (a.2.2 Y v t)
  have g := f F b i
  exact ⟨n,F,b,g,move d v n i g (less (reflSub _)) c⟩

theorem rankBarrier (h : hereditary P) (d : FaceCount.Ground M.D)
    {p : Nat} (rank : rankAtMost P p) (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (few : (p-1)*L.length < p*(q+1)) (cost : editedBudget M E L.length)
    (safe : replaces M.c P E) (x : old P E X) :
    live M P X ↔ live M (old P E) X :=
  freeze h d (rankRule h d rank cover rs low few cost) (replacement d safe) x

theorem graphRule (h : hereditary P) (d : FaceCount.Ground M.D)
    (pair : pairwise P) (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (few : L.length < 2*(q+1)) (cost : editedBudget M E L.length) :
    direct M P E := by
  exact rankRule h d (rankTwo pair) cover rs low (by simpa using few) cost

theorem graphBarrier (h : hereditary P) (d : FaceCount.Ground M.D)
    (pair : pairwise P) (cover : ∀ F, birth P E F ↔ F ∈ L)
    (rs : ∀ j i, M.r i ≤ M.s j i) (low : slack M E q)
    (few : L.length < 2*(q+1)) (cost : editedBudget M E L.length)
    (safe : replaces M.c P E) (x : old P E X) :
    live M P X ↔ live M (old P E) X :=
  freeze h d (graphRule h d pair cover rs low few cost) (replacement d safe) x

end ColorLayer
