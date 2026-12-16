import DemandCycle

/- Dead heavy leaves are rows. A neighbour is an incident ready centre.
   A certificate stores one attained lower bound per centre. -/
namespace StarCache
open Cone BlockTools UniformChange

variable {X Y : Type} {p t : Nat}

structure Index (X Y : Type) where
  adj : X → Y → Prop
  degree : X → Nat
  score : Y → Nat
  arg : Y → X

variable {G H : Index X Y}

def high (G : Index X Y) (x : X) (y : Y) :=
  G.adj x y ∧ G.degree x ≤ G.score y

def cover (G : Index X Y) (t : Nat) (x : X) :=
  (∀ y, G.adj x y → G.degree x ≤ G.score y) ∨ Many (t+1) (high G x)

structure Good (G : Index X Y) (p t : Nat) : Prop where
  small : ∀ x, ¬ Many p (G.adj x)
  valid : ∀ y, (∃ x, G.adj x y) →
    G.adj (G.arg y) y ∧ G.score y ≤ G.degree (G.arg y)
  all : ∀ x, cover G t x

-- If an old group of t+1 high scores and the t querying peers were
-- disjoint this leaf would already be alive.
theorem meet {U T S : Y → Prop} (cut : p ≤ t + (t+1)) (dead : ¬ Many p S)
    (a : Many t T) (b : Many (t+1) U)
    (l : ∀ y, T y → S y) (r : ∀ y, U y → S y) :
    ∃ y, T y ∧ U y := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨f,h,inj⟩ := b
  let V := fun y => ∃ i, f i = y
  have n : size (t+1) V := by
    refine ⟨⟨f,fun i => ⟨i,rfl⟩,inj⟩,?_⟩
    intro many
    have lim := bound (xs := (List.finRange (t+1)).map f) many (by
      rintro y ⟨i,e⟩
      exact List.mem_map.mpr ⟨i,by exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩,e⟩)
    simp at lim; omega
  have sub : ∀ y, V y → U y := by rintro _ ⟨i,rfl⟩; exact h _
  exact dead (weaken cut (inside n (fun y s => r y (sub y s))
    (mono (fun y q => ⟨l y q,fun v => no ⟨y,q,sub y v⟩⟩) a)))

def peers (G : Index X Y) (S : X → Prop) (y : Y) :=
  ∀ x, G.adj x y ↔ S x

-- Probe all neighbours at any one member of S. Other candidates may
-- overstate the answer, so check the stored witness against S.
theorem probe (pos : 0 < t) (ok : Good G p t) (cut : p ≤ t + (t+1)) {S : X → Prop}
    (group : Many t (peers G S)) {z : X} (hit : S z) (v : Nat) :
    (∃ x, S x ∧ v ≤ G.degree x) ↔
      ∃ y, G.adj z y ∧ S (G.arg y) ∧ v ≤ G.score y := by
  constructor
  · rintro ⟨x,h,d⟩
    have some : ∃ y, peers G S y ∧ G.degree x ≤ G.score y := by
      rcases ok.all x with low|big
      · obtain ⟨f,g,_⟩ := group
        have m := g ⟨0,pos⟩
        exact ⟨_,m,low _ ((m x).mpr h)⟩
      · obtain ⟨y,a,b⟩ := meet cut (ok.small x) group big
          (fun _ g => (g x).mpr h) (fun _ g => g.1)
        exact ⟨y,a,b.2⟩
    obtain ⟨y,m,r⟩ := some
    have e := (m z).mpr hit
    exact ⟨y,e,(m _).mp (ok.valid _ ⟨_,e⟩).1,Nat.le_trans d r⟩
  · rintro ⟨y,e,h,d⟩
    exact ⟨_,h,Nat.le_trans d (ok.valid _ ⟨_,e⟩).2⟩

structure Grow (G H : Index X Y) : Prop where
  keep : ∀ x y, G.adj x y → H.adj x y
  nondec : ∀ y, G.score y ≤ H.score y

theorem retained (m : Grow G H) {x} (c : cover G t x)
    (same : H.degree x = G.degree x) (off : ∀ y, H.adj x y → G.adj x y) :
    cover H t x := by
  have up (y) (h : G.degree x ≤ G.score y) : H.degree x ≤ H.score y := by
    rw [same]
    exact Nat.le_trans h (m.nondec _)
  rcases c with h|h
  · exact Or.inl (fun y e => up _ (h y (off _ e)))
  · exact Or.inr (mono (fun y q => ⟨m.keep _ _ q.1,up y q.2⟩) h)

theorem point (ok : Good G p t) (m : Grow G H) (x : X)
    (away : ∀ z, z ≠ x → H.degree z = G.degree z ∧ ∀ y, H.adj z y → G.adj z y)
    (refresh : ∀ y, H.adj x y → H.degree x ≤ H.score y) :
    ∀ z, cover H t z := by
  intro z
  by_cases h : z = x
  · subst z
    exact Or.inl refresh
  exact retained m (ok.all _) (away _ h).1 (away _ h).2

theorem batch (ok : Good G p t) (m : Grow G H) {S : X → Prop}
    (group : Many (t+1) (peers H S))
    (away : ∀ x, ¬ S x → H.degree x = G.degree x ∧ ∀ y, H.adj x y → G.adj x y)
    {z : X} (hit : S z) (top : ∀ x, S x → H.degree x ≤ H.degree z)
    (refresh : ∀ y, H.adj z y → H.degree z ≤ H.score y) :
    ∀ x, cover H t x := by
  intro x
  by_cases h : S x
  · exact Or.inr (mono (fun y e =>
      ⟨(e x).mpr h,Nat.le_trans (top _ h) (refresh _ ((e z).mpr hit))⟩) group)
  exact retained m (ok.all _) (away _ h).1 (away _ h).2

end StarCache
