import DemandCycle

namespace QuotaPorts
open DemandCycle DeltaFamily Cone

-- A port is a vertex in the core, an edge to an apex in the triangle
-- graph, or a side of a marked rectangle in the bipartite graph.
-- Each supporting pattern checks the other port and auxiliary records.
variable {V I W : Type} {G : System V I}

structure Frame (V I W : Type) where
  present : W → Prop
  uses : V → I → V → W → Prop
  stable : (W → Prop) → Prop
  full : stable present

variable {F : Frame V I W}

def contact (F : Frame V I W) (u : V) (i : I) (v : V) (A : W → Prop) :=
  ∃ w, F.uses u i v w ∧ A w

def feasible (G : System V I) (F : Frame V I W) (S : SetOf V) (A : W → Prop) :=
  sub A F.present ∧ F.stable A ∧ ∀ u, S u → ∀ i,
    Many (G.need u i) (fun v => contact F u i v A ∧ S v)

def projects (G : System V I) (F : Frame V I W) :=
  ∀ u i v, G.edge u i v ↔ contact F u i v F.present

theorem project {S : SetOf V} {A : W → Prop} (map : projects G F)
    (h : feasible G F S A) : sub S (step G S) := by
  intro u m i
  apply BlockTools.mono _ (h.2.2 u m i)
  rintro v ⟨⟨w,d,t⟩,l⟩
  exact ⟨(map u i v).mpr ⟨w,d,h.1 _ t⟩,l⟩

theorem lift {S : SetOf V} (map : projects G F) (h : sub S (step G S)) :
    feasible G F S F.present := by
  exact ⟨fun _ p => p,F.full,fun u m i =>
    BlockTools.mono (fun v p => ⟨(map u i v).mp p.1,p.2⟩) (h u m i)⟩

theorem ports (map : projects G F) (u : V) :
    (∃ S A, feasible G F S A ∧ S u) ↔ live G u := by
  constructor
  · rintro ⟨S,A,h,m⟩
    exact ⟨S,project map h,m⟩
  rintro ⟨S,h,m⟩
  exact ⟨S,_,lift map h,m⟩

theorem auxiliaries (map : projects G F) (w : W) :
    (∃ S A, feasible G F S A ∧ A w) ↔ F.present w := by
  constructor
  · rintro ⟨S,A,h,m⟩
    exact h.1 _ m
  intro m
  exact ⟨_,_,lift map greatest,m⟩

theorem changes {H : System V I} {D : Frame V I W}
    (before : projects G F) (after : projects H D) :
    ((∃ u, (∃ S A, feasible H D S A ∧ S u) ∧ ¬(∃ S A, feasible G F S A ∧ S u)) ∨
     (∃ w, F.present w ∧ (∃ S A, feasible H D S A ∧ A w) ∧ ¬(∃ S A, feasible G F S A ∧ A w))) ↔
      ∃ u, live H u ∧ ¬live G u := by
  simp only [ports before, ports after, auxiliaries before, auxiliaries after]
  constructor
  · rintro (h | ⟨w,p,_,n⟩)
    · exact h
    exact (n p).elim
  exact Or.inl

end QuotaPorts
