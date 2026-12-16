import QuotaUpdate

namespace MixedBlock
open DemandCycle DeltaFamily

variable {V I : Type} (G H : System V I) (B : V → Prop)

def extend (T S : V → Prop) (x : V) := B x ∧ S x ∨ ¬ B x ∧ T x

def localBit (T : V → Prop) (x : V) :=
  ∃ S, (∀ y, B y → S y → step G (extend B T S) y) ∧ S x

-- Every consulted external bit has already been solved. There is no
-- requirement about the table on vertices not read from this block.
def accurate (T : V → Prop) :=
  ∀ x, B x → ∀ i y, G.edge x i y → ¬ B y → (T y ↔ live G y)

theorem solve {T : V → Prop} (ok : accurate G B T) {x : V} (b : B x) :
    live G x ↔ localBit G B T x := by
  constructor
  · intro h
    refine ⟨live G,?_,h⟩
    intro y by' p i
    apply BlockTools.mono _ (greatest y p i)
    rintro z ⟨e,l⟩
    by_cases a : B z
    · exact ⟨e,.inl ⟨a,l⟩⟩
    exact ⟨e,.inr ⟨a,(ok y by' i z e a).mpr l⟩⟩
  · rintro ⟨S,h,p⟩
    let U := fun y => live G y ∨ (B y ∧ S y)
    refine ⟨U,?_,.inr ⟨b,p⟩⟩
    rintro y (l|⟨by',s⟩) i
    · exact BlockTools.mono (fun _ q => ⟨q.1,.inl q.2⟩) (greatest y l i)
    apply BlockTools.mono _ (h y by' s i)
    rintro z ⟨e,t|⟨a,q⟩⟩
    · exact ⟨e,.inr t⟩
    exact ⟨e,.inl ((ok y by' i z e a).mp q)⟩

structure Edit (D : V → Prop) : Prop where
  grows : ∀ S, sub (step G S) (step H S)
  off : ∀ S x, ¬ B x → (step H S x ↔ step G S x)
  disjoint : ∀ x, D x → ¬ B x
  closed : ∀ x, D x → ∀ i y, H.edge x i y → D y
  exitEdge : ∀ x, B x → ∀ i y, H.edge x i y → ¬ B y → D y

variable {D : V → Prop}

theorem downstream (e : Edit G H B D) : accurate H B (live G) := by
  intro x b i y m n
  exact ⟨QuotaUpdate.grow e.grows y,
    QuotaUpdate.unchanged (fun S z p => e.off S z (e.disjoint z p))
      e.closed y (e.exitEdge x b i y m n)⟩

theorem global (e : Edit G H B D) :
    (∃ x, live H x ∧ ¬live G x) ↔
      ∃ x, B x ∧ localBit H B (live G) x ∧ ¬live G x := by
  constructor
  · rintro ⟨x,l,n⟩
    apply Classical.byContradiction
    intro no
    refine n ⟨live H,?_,l⟩
    intro y p
    by_cases b : B y
    · have old : live G y := Classical.byContradiction (fun q =>
        no ⟨y,b,(solve H B (downstream G H B e) b).mp p,q⟩)
      exact mono (QuotaUpdate.grow e.grows) _ (greatest y old)
    exact (e.off _ y b).mp (greatest y p)
  · rintro ⟨x,b,l,n⟩
    exact ⟨x,(solve H B (downstream G H B e) b).mpr l,n⟩

-- A fresh shadow has all auxiliary objects permanently alive.
-- The projected feasibility test and its converse suffice, without
-- needing an identity between the physical and logical vertex sets.
variable {W : Type} {J : Type} (A : System W J) (f : V → W) (T : V → Prop)

structure Shadow : Prop where
  pinned : ∀ w, (¬ ∃ x, B x ∧ f x = w) → live A w
  project : ∀ x, B x → live A (f x) → localBit G B T x
  lift : ∀ x, B x → localBit G B T x → live A (f x)

theorem noSpurious (s : Shadow G B A f T) (w : W) (h : ¬live A w) :
    ∃ x, B x ∧ f x = w ∧ ¬localBit G B T x := by
  obtain ⟨x,b,e⟩ := Classical.byContradiction (fun n => h (s.pinned w n))
  exact ⟨x,b,e,fun l => h (e ▸ s.lift x b l)⟩

theorem transfer (e : Edit G H B D) (A' : System W J)
    (s : Shadow G B A f (live G)) (s' : Shadow H B A' f (live G)) :
    (∃ x, live H x ∧ ¬live G x) ↔ (∃ w, live A' w ∧ ¬live A w) := by
  rw [global G H B e]
  have h : accurate G B (live G) := fun _ _ _ _ _ _ => Iff.rfl
  constructor
  · rintro ⟨x,b,l,n⟩
    exact ⟨f x,s'.lift _ b l,fun q => n ((solve G B h b).mpr (s.project x b q))⟩
  · rintro ⟨w,l,n⟩
    obtain ⟨x,b,rfl,m⟩ := noSpurious G B A f (live G) s w n
    exact ⟨x,b,s'.project x b l,fun p => m ((solve G B h b).mp p)⟩

end MixedBlock
