import StarTrace

/- Admission to the half-threshold index. Ineligible names have an
   empty indexed neighbourhood, irrespective of their raw incidences. -/
namespace KernelEntry
open StarCache StarTrace Cone BlockTools

variable {X Y : Type} {x r : X} {p t : Nat}
variable {G H : Index X Y}

-- The supplied ready column already has a sample whenever one exists.
theorem sample (g : Good G p t) (y : Y) (S : X → Prop) (h : peers G S y) :
    (∃ x, S x) ↔ S (G.arg y) := by
  constructor
  · rintro ⟨x,e⟩
    exact (h _).mp (g.valid _ ⟨x,(h _).mpr e⟩).1
  · exact fun a => ⟨_,a⟩

-- Even a formerly ineligible row can receive arbitrarily many columns.
-- Times are measured at the *first* ready incidence with this row.
structure Forest (X Y : Type) where
  adj : X → Y → Prop
  seed : X → Y → Prop
  link : Y → Y → Prop
  born : Y → Nat
  entry : X → Y → Nat
  exactSeed : ∀ x y, seed x y → adj x y
  order : ∀ y z, link y z → born y < born z
  copied : ∀ x y z, adj x y → link y z → entry x y < born z →
    adj x z ∧ entry x z = born z ∧ ¬ seed x z
  origin : ∀ x z, adj x z → seed x z ∨
    ∃ y, adj x y ∧ link y z ∧ entry x y < born z
  single : ∀ y w z, link y z → link w z → y = w

variable (F : Forest X Y)

inductive Scan (x : X) : Y → Nat → Prop
  | initial {y} : F.seed x y → Scan x y (F.entry x y)
  | newer {y z n} : Scan x y n → F.link y z → n < F.born z → Scan x z (F.born z)

theorem correct {y : Y} {n : Nat} (s : Scan F x y n) :
    F.adj x y ∧ F.entry x y = n := by
  induction s with
  | initial a => exact ⟨F.exactSeed _ _ a,rfl⟩
  | newer _ l b ih =>
    rw [← ih.2] at b
    obtain ⟨e,d,_⟩ := F.copied _ _ _ ih.1 l b
    exact ⟨e,d⟩

theorem recover (x : X) (y : Y) : F.adj x y ↔ Scan F x y (F.entry x y) := by
  refine ⟨?_,fun h => (correct F h).1⟩
  suffices ∀ n z, F.born z < n → F.adj x z → Scan F x z (F.entry x z) from
    this _ y (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro z b; omega
  | succ n ih =>
    intro z b e
    rcases F.origin _ _ e with u|⟨w,a,l,d⟩
    · exact .initial u
    have := F.order _ _ l
    rw [(F.copied _ _ _ a l d).2.1]
    exact .newer (ih w (by omega) a) l d

theorem once {y z : Y} (a : F.adj x y) (l : F.link y z) (d : F.entry x y < F.born z) :
    ¬ F.seed x z ∧ ∀ w, F.link w z → w = y :=
  ⟨(F.copied _ _ _ a l d).2.2,fun _ h => F.single _ _ _ h l⟩


structure Admission (G H : Index X Y) (x r : X) : Prop where
  fresh : ∀ y, ¬ G.adj x y
  clone : ∀ y, H.adj x y ↔ G.adj r y
  degree : H.degree x = G.degree r
  off : ∀ z, z ≠ x → H.degree z = G.degree z ∧ ∀ y, H.adj z y ↔ G.adj z y
  score : ∀ y, G.score y ≤ H.score y
  notify : ∀ y, H.adj x y → H.degree x ≤ H.score y
  witness : ∀ y, (H.arg y = x ∧ H.adj x y ∧ H.score y = H.degree x) ∨
    (H.arg y = G.arg y ∧ H.score y = G.score y)

theorem preserve (a : Admission G H x r) (g : Good G p t) : Good H p t := by
  have keep : ∀ z y, G.adj z y → H.adj z y := by
    intro z y m
    by_cases e : z = x
    · subst z; exact (a.fresh _ m).elim
    exact ((a.off z e).2 _).mpr m
  refine ⟨?_,?_,StarCache.point g ⟨keep,a.score⟩ x
    (fun z e => ⟨(a.off z e).1,fun y => ((a.off z e).2 y).mp⟩) a.notify⟩
  · intro z n
    by_cases e : z = x
    · subst z
      exact g.small _ (mono (fun y => (a.clone y).mp) n)
    exact g.small _ (mono (fun y => ((a.off z e).2 y).mp) n)
  · rintro y ⟨z,m⟩
    rcases a.witness y with ⟨e,l,h⟩|⟨e,h⟩
    · rw [e,h]
      exact ⟨l,Nat.le_refl _⟩
    have old : ∃ w, G.adj w y := by
      by_cases u : z = x
      · subst z; exact ⟨r,(a.clone _).mp m⟩
      exact ⟨z,((a.off z u).2 _).mp m⟩
    obtain ⟨adj,lo⟩ := g.valid _ old
    have ne : G.arg y ≠ x := by
      intro u
      exact a.fresh y (u ▸ adj)
    rw [e,h,(a.off _ ne).1]
    exact ⟨keep _ _ adj,lo⟩

theorem short {a b : Nat} (u : a ≤ t+1) (v : t ≤ b) (dead : b < a) :
    b = t ∧ a = t+1 := by omega

end KernelEntry
