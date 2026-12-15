import SignedRing
import LossSAT

/- For a 3-CNF, each clause slot has at most eight local assignments.
   Using all local bits removes the multiplicity from choosing a true literal. -/
namespace SignedCNF
open LossSAT DeltaFamily SignedRing
variable {I C V : Type} (F : Formula I C)
abbrev Slot (I C : Type) := Sum I C
def scope : Slot I C → I → Prop
  | .inl i, j => j = i
  | .inr c, j => ∃ b, F c j b
structure Row where
  slot : Slot I C
  bit : I → Bool
  outside : ∀ i, ¬scope F slot i → bit i = false
  good : ∀ c, slot = .inr c → ∃ i, F c i (bit i)

variable {F}
def clash (a b : Row F) :=
  ∃ i, scope F a.slot i ∧ scope F b.slot i ∧ a.bit i ≠ b.bit i

theorem eqRow {a b : Row F} (s : a.slot = b.slot)
    (h : ∀ i, scope F a.slot i → a.bit i = b.bit i) : a = b := by
  have bits : a.bit = b.bit := by
    funext i
    by_cases d : scope F a.slot i
    · exact h i d
    · exact (a.outside _ d).trans (b.outside _ (s ▸ d)).symm
  cases a; cases b; simp_all

theorem same (a b : Row F) (s : a.slot = b.slot) (ne : a ≠ b) : clash a b := by
  apply Classical.byContradiction
  exact fun no => ne (eqRow s fun i t => Classical.byContradiction fun e => no ⟨i,t,s ▸ t,e⟩)

def table (F : Formula I C) (f : I → Bool) : SetOf (Row F) :=
  fun a => ∀ i, scope F a.slot i → a.bit i = f i

variable {f g : I → Bool}

theorem entry (h : Sat F f) (s : Slot I C) : ∃ a : Row F, table F f a ∧ a.slot = s := by
  classical
  let b := fun i => if scope F s i then f i else false
  have ok : ∀ c, s = .inr c → ∃ i, F c i (b i) := by
    rintro c rfl
    obtain ⟨i,t⟩ := h c
    have e : scope F (.inr c) i := ⟨_,t⟩
    exact ⟨i,by simpa [b,e] using t⟩
  exact ⟨⟨s,b,fun i u => by simp [b,u],ok⟩,fun i e => if_pos e,rfl⟩

theorem unique (h : Sat F f) (e : table F f = table F g) : f = g := by
  funext i
  obtain ⟨a,u,s⟩ := entry h (.inl i)
  have v : table F g a := e ▸ u
  have d : scope F a.slot i := by rw [s]; exact rfl
  exact (u i d).symm.trans (v i d)

structure Encoding (F : Formula I C) (D : Layout V (Slot I C) (Row F)) : Prop where
  index : D.slot = Row.slot
  bans : D.clash = clash

variable {D : Layout V (Slot I C) (Row F)} {A : SetOf (Row F)}
theorem decode (e : Encoding F D) : D.valid A ↔ ∃ f, Sat F f ∧ A = table F f := by
  constructor
  · rintro ⟨h,t⟩
    unfold Layout.safe at h
    rw [e.bans] at h
    rw [e.index] at t
    let a := fun i => Classical.choose (t i)
    have m : ∀ i, A (a i) := fun i => (Classical.choose_spec (t i)).1
    have s : ∀ i, (a i).slot = i := fun i => (Classical.choose_spec (t i)).2
    let f := fun i => (a (.inl i)).bit i
    have hit : ∀ x, A x → table F f x := by
      intro x v i u
      have d : scope F (a (.inl i)).slot i := by rw [s]; exact rfl
      exact Classical.byContradiction fun n => h _ v _ (m (.inl i)) ⟨i,u,d,n⟩
    refine ⟨f,?_,antisym hit ?_⟩
    · intro c
      obtain ⟨i,g⟩ := (a (.inr c)).good c (s _)
      have d : scope F (a (.inr c)).slot i := by rw [s]; exact ⟨_,g⟩
      exact ⟨i,by rw [←hit _ (m _) i d]; exact g⟩
    · intro x v
      have q := s x.slot
      have eq : a x.slot = x :=
        eqRow q (fun i u => (hit _ (m _) i u).trans (v i (q ▸ u)).symm)
      exact eq ▸ m x.slot
  · rintro ⟨f,h,rfl⟩
    constructor
    · unfold Layout.safe
      rw [e.bans]
      rintro a u b v ⟨i,g,q,n⟩
      exact n ((u i g).trans (v i q).symm)
    · rw [e.index]
      exact entry h

variable {p n : Score V} {k r : Nat} {S : SetOf V}

theorem classify (e : Encoding F D) (l : D.Local p n k r) :
    (meets p n k r S ∧ ∃ x, S x) ↔ ∃ f, Sat F f ∧ S = D.build (table F f) := by
  constructor
  · rintro ⟨m,v⟩
    obtain ⟨a,b⟩ := Layout.sound l m v
    obtain ⟨f,h,g⟩ := (decode e).mp a
    exact ⟨f,h,b.trans (congrArg D.build g)⟩
  · rintro ⟨f,h,rfl⟩
    obtain ⟨i⟩ := l.index
    exact ⟨Layout.complete l ((decode e).mpr ⟨f,h,rfl⟩),_,.inl ⟨i,D.tip i⟩⟩

theorem inject (D : Layout V (Slot I C) (Row F)) (h : Sat F f)
    (e : D.build (table F f) = D.build (table F g)) : f = g := by
  have t := congrArg D.read e
  rw [D.undo,D.undo] at t
  exact unique h t

theorem flip (e : Encoding F D) (l : D.Local p n k r) (a : Row F)
    (lock : ∀ f, Sat F f → table F f a) :
    birth (meets p n k r) (fun x => x = D.mark a) S ↔
    ∃ f, Sat F f ∧ S = D.build (table F f) := by
  rw [birthIff]
  constructor
  · exact fun t => (classify e l).mp ⟨t.1.1,_,t.2 _ rfl⟩
  · rintro ⟨f,h,rfl⟩
    refine ⟨Layout.maximalIff l ((decode e).mpr ⟨f,h,rfl⟩),?_⟩
    rintro x rfl
    exact .inr ⟨a,lock _ h,D.inside _⟩
end SignedCNF
