import ColorLayer

namespace ColorLayer
open DeltaFamily ColorCount
variable {V I J : Type} {P : Family V} {E X F : SetOf V}
  {M : Model V I J} {L : List (SetOf V)}

/- Seeds are read from facets, without consulting the peeled output. -/
def seed (M : Model V I J) (P : Family V) (E X : SetOf V) :=
  obj M X ∧ ∃ F, birth P E F ∧ sub X F ∧ fits M F X

def retain (M : Model V I J) (P : Family V) (E : SetOf V) (A : Family V) (X : SetOf V) :=
  ∃ S, S X ∧ ∀ Y, S Y → old P E Y ∧ obj M Y ∧ (A Y ∨ enough M (old P E) S Y)

def pinned (M : Model V I J) (P : Family V) (E : SetOf V) := retain M P E (seed M P E)

theorem forced (d : FaceCount.Ground M.D) (h : hereditary P) (z : seed M P E X) :
    live M P X := by
  obtain ⟨a,_,b,c,f⟩ := z
  exact block d h b.1.1 c a f

theorem incident (h : hereditary P) (d : FaceCount.Ground M.D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates M P E)
    {j : J} {W : SetOf V} (a : active M P (live M P) j W) (e : sub E W)
    (n : obj M X) (x : sub X W) : seed M P E X := by
  obtain ⟨F,Y,b,i,u,v,f⟩ := descend h d cover sep a e
  exact ⟨n,F,b,comp x i,move d v n u (comp x i) (less (reflSub _)) f⟩

theorem fresh (h : hereditary P) (d : FaceCount.Ground M.D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates M P E)
    (p : sub E X) : live M P X ↔ seed M P E X := by
  refine ⟨fun l => ?_,forced d h⟩
  obtain ⟨z,n,t⟩ := greatest X l
  by_cases w : ∃ j, 0 < M.k j
  · obtain ⟨j,u⟩ := w
    obtain ⟨f,q,_⟩ := t j
    have b := q ⟨0,u⟩
    exact incident h d cover sep b.2 (comp p b.1) n b.1
  obtain ⟨m,i⟩ := NetDelta.complete h d.all z
  refine ⟨n,_,birthIff.mpr ⟨m,comp p i⟩,i,?_⟩
  intro j
  have e : M.k j = 0 := Nat.eq_zero_of_not_pos (fun b => w ⟨j,b⟩)
  rw [e]
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def direct (M : Model V I J) (P : Family V) (E : SetOf V) :=
  ∀ j W X, active M P (live M P) j W → sub E W → obj M X → sub X W → seed M P E X

theorem localRule (h : hereditary P) (d : FaceCount.Ground M.D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates M P E) :
    direct M P E := fun _ _ _ => incident h d cover sep

/-- Recompute on the old incidence graph only. Seeded old objects
    are exempt from the threshold. All other old witnesses are unchanged. -/
theorem recompute (h : hereditary P) {A : Family V}
    (keepA : ∀ Y, A Y → live M P Y)
    (rule : ∀ j W X, active M P (live M P) j W → sub E W → obj M X → sub X W → A X)
    (x : old P E X) : live M P X ↔ retain M P E A X := by
  constructor
  · intro l
    let S := fun Y => old P E Y ∧ live M P Y
    refine ⟨S,⟨x,l⟩,?_⟩
    rintro Y ⟨u,v⟩
    obtain ⟨_,n,t⟩ := greatest Y v
    refine ⟨u,n,?_⟩
    by_cases no : A Y
    · exact .inl no
    right
    intro j
    apply BlockTools.mono _ (t j)
    rintro W ⟨i,a⟩
    have f : ¬sub E W := fun e => no (rule _ _ _ a e n i)
    exact ⟨i,⟨a.1,f⟩,a.2.1,fun Z m b =>
      ⟨⟨h _ _ b a.1,fun r => f (comp r b)⟩,a.2.2 Z m b⟩⟩
  · rintro ⟨S,l,v⟩
    let T := fun Y => S Y ∨ live M P Y
    have keep (Y) (p : live M P Y) : P Y ∧ obj M Y ∧ enough M P T Y := by
      obtain ⟨a,b,c⟩ := greatest _ p
      exact ⟨a,b,mapEnough c (fun _ t => t) (fun _ t => .inr t)⟩
    refine ⟨T,?_,.inl l⟩
    rintro Y (t|t)
    · obtain ⟨a,b,c|c⟩ := v _ t
      · exact keep Y (keepA _ c)
      exact ⟨a.1,b,mapEnough c (fun _ z => z.1) (fun _ z => .inl z)⟩
    exact keep Y t

theorem detect (h : hereditary P) {A : Family V}
    (keepA : ∀ Y, A Y → live M P Y)
    (rule : ∀ j W X, active M P (live M P) j W → sub E W → obj M X → sub X W → A X) :
    (∃ X, old P E X ∧ live M P X ∧ ¬live M (old P E) X) ↔
    ∃ X, old P E X ∧ A X ∧ ¬live M (old P E) X := by
  constructor
  · rintro ⟨X,x,l,n⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨S,p,t⟩ := (recompute h keepA rule x).mp l
    let T := fun Y => S Y ∨ live M (old P E) Y
    have keep (Y) (v : live M (old P E) Y) :
        old P E Y ∧ obj M Y ∧ enough M (old P E) T Y := by
      obtain ⟨a,b,c⟩ := greatest _ v
      exact ⟨a,b,mapEnough c (fun _ z => z) (fun _ z => .inr z)⟩
    refine n ⟨T,?_,.inl p⟩
    rintro Y (q|q)
    · obtain ⟨a,b,c|c⟩ := t _ q
      · exact keep Y (Classical.byContradiction (fun r => no ⟨Y,a,c,r⟩))
      exact ⟨a,b,mapEnough c (fun _ z => z) (fun _ z => .inl z)⟩
    exact keep Y q
  · rintro ⟨X,a,b,n⟩
    exact ⟨X,a,keepA _ b,n⟩

theorem reduce (h : hereditary P) (d : FaceCount.Ground M.D)
    (rule : direct M P E)
    (x : old P E X) : live M P X ↔ pinned M P E X :=
  recompute h (fun _ => forced d h) rule x

theorem flag (h : hereditary P) (d : FaceCount.Ground M.D)
    (rule : direct M P E) :
    (∃ X, old P E X ∧ live M P X ∧ ¬live M (old P E) X) ↔
    ∃ X, old P E X ∧ seed M P E X ∧ ¬live M (old P E) X :=
  detect h (fun _ => forced d h) rule

def backup (M : Model V I J) (P : Family V) (E : SetOf V) :=
  ∀ F, birth P E F → ∀ x, E x →
    ∃ Q, old P E Q ∧ sub (drop F x) Q ∧ le M.D M.c F Q

theorem freeze (h : hereditary P) (d : FaceCount.Ground M.D)
    (rule : direct M P E)
    (safe : backup M P E) (x : old P E X) : live M P X ↔ live M (old P E) X := by
  refine ⟨fun t => Classical.byContradiction fun n => ?_,lift⟩
  obtain ⟨Y,y,⟨b,F,f,l,g⟩,u⟩ := (flag h d rule).mp ⟨X,x,t,n⟩
  obtain ⟨z,p,q⟩ : ∃ z, E z ∧ ¬Y z := Classical.byContradiction fun no =>
    y.2 (fun z m => Classical.byContradiction fun r => no ⟨z,m,r⟩)
  obtain ⟨Q,o,i,v⟩ := safe F f z p
  have m : sub Y Q := fun a j => i a ⟨l _ j,fun e => q (e ▸ j)⟩
  have her : hereditary (old P E) :=
    fun _ _ a w => ⟨h _ _ a w.1,fun z => w.2 (comp z a)⟩
  exact u (block d her o m b (move d b b l m v g))

def replaces (c : V → I) (P : Family V) (E : SetOf V) :=
  ∀ F, birth P E F → ∀ x, E x →
    ∃ z, ¬F z ∧ c z = c x ∧ old P E (DeltaFamily.put (drop F x) z)

theorem replacement (d : FaceCount.Ground M.D) (a : replaces M.c P E) :
    backup M P E := by
  intro F m x e
  obtain ⟨z,t,b,o⟩ := a F m x e
  refine ⟨_,o,fun _ u => .inl u,?_⟩
  intro i
  by_cases r : M.c x = i
  · have q : part M.c (DeltaFamily.put (drop F x) z) i =
        DeltaFamily.put (drop (part M.c F i) x) z := by
      apply antisym
      · rintro v ⟨p|p,f⟩
        · exact .inl ⟨⟨p.1,f⟩,p.2⟩
        exact .inr p
      · rintro _ (p|p)
        · exact ⟨.inl ⟨p.1.1,p.2⟩,p.1.2⟩
        exact ⟨.inr p,by rw [p,b,r]⟩
    have y : part M.c F i x := ⟨(birthIff.mp m).2 _ e,r⟩
    have u : Mass.num M.D (drop (part M.c F i) x) + 1 = size M.D M.c F i :=
      FrozenBound.minus d.nd _ _ (d.all x) y
    change _ ≤ Mass.num M.D _
    rw [q,FaceCount.plus d _ (fun p => t p.1.1),u]
    exact Nat.le_refl _
  · exact Mass.mono _ (fun v _ p => ⟨.inl ⟨p.1,fun g => r (g ▸ p.2)⟩,p.2⟩)

theorem barrier (h : hereditary P) (d : FaceCount.Ground M.D)
    (rs : ∀ j i, M.r i ≤ M.s j i)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (low : budget M E L.length)
    (safe : replaces M.c P E) (x : old P E X) :
    live M P X ↔ live M (old P E) X :=
  freeze h d (localRule h d cover (small d h rs cover low)) (replacement d safe) x

/-- If every edited type has identical object and witness coordinates,
    no new witness touches any old object. No birth limit is needed. -/
theorem inert (h : hereditary P) (d : FaceCount.Ground M.D)
    (fixed : ∀ j x, E x → M.r (M.c x) = M.s j (M.c x))
    (x : old P E X) : live M P X ↔ live M (old P E) X := by
  refine ⟨fun t => ?_,lift⟩
  let S := fun Y => old P E Y ∧ live M P Y
  refine ⟨S,?_,x,t⟩
  rintro Y ⟨u,v⟩
  obtain ⟨_,n,g⟩ := greatest _ v
  refine ⟨u,n,fun j => BlockTools.mono ?_ (g j)⟩
  rintro W ⟨i,p,m,b⟩
  have f : ¬sub E W := by
    intro a
    apply u.2
    intro z r
    apply Classical.byContradiction
    intro q
    have l : size M.D M.c Y (M.c z) + 1 ≤ size M.D M.c W (M.c z) :=
      Mass.strict (d.all z) ⟨a _ r,rfl⟩ (fun y => q y.1) (fun _ _ => restrict i _ _ _)
    rw [n _,m _,fixed j z r] at l
    omega
  exact ⟨i,⟨p,f⟩,m,fun Z w y => ⟨⟨h _ _ y p,fun a => f (comp a y)⟩,b Z w y⟩⟩
end ColorLayer
