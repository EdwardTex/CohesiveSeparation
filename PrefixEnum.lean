import DeltaFamily

namespace PrefixEnum
open DeltaFamily
open scoped Classical
variable {V : Type} {P : Family V} {U S T : SetOf V} {D : List V} {x : V}

def within (P : Family V) (D : List V) : Family V :=
  fun A => P A ∧ ∀ y, A y → y ∈ D
abbrev node (P : Family V) (D : List V) := maximal (within P D)
def cut (D : List V) (S : SetOf V) : SetOf V := fun y => S y ∧ y ∈ D
def localNode (P : Family V) (S : SetOf V) (x : V) :=
  maximal (fun A => P A ∧ sub A (put S x))

noncomputable def greedy (P : Family V) : List V → SetOf V → SetOf V
  | [], A => A
  | x::D, A => greedy P D (if P (put A x) then put A x else A)

theorem closure (her : hereditary P) (D : List V) (p : P S) :
    let B := greedy P D S
    P B ∧ sub S B ∧ (∀ y, B y → S y ∨ y ∈ D) ∧
      ∀ y ∈ D, P (put B y) → B y := by
  induction D generalizing S with
  | nil => exact ⟨p,reflSub _,fun _ a => .inl a,fun _ m => (List.not_mem_nil m).elim⟩
  | cons x D ih =>
    simp only [greedy]
    split
    next q =>
      obtain ⟨a,s,b,m⟩ := ih q
      refine ⟨a,fun y u => s y (.inl u),?_,?_⟩
      · intro y u
        rcases b y u with (v|e)|v
        · exact .inl v
        · exact .inr (List.mem_cons.mpr (.inl e))
        · exact .inr (List.mem_cons.mpr (.inr v))
      · intro y l w
        rcases List.mem_cons.mp l with rfl|t
        · exact s _ (.inr rfl)
        · exact m _ t w
    next q =>
      obtain ⟨a,s,b,m⟩ := ih p
      refine ⟨a,s,fun y u => (b y u).imp_right (List.mem_cons_of_mem _),?_⟩
      intro y l w
      rcases List.mem_cons.mp l with e|t
      · subst y
        exact (q (her _ _ (fun z h => h.imp_left (s z)) w)).elim
      · exact m _ t w

noncomputable def parent (P : Family V) (D : List V) (T : SetOf V) :=
  greedy P D (cut D T)

theorem parentNode (her : hereditary P) (p : P T) (D : List V) :
    node P D (parent P D T) ∧ sub (cut D T) (parent P D T) := by
  have s : P (cut D T) := her _ T (fun _ a => a.1) p
  obtain ⟨a,b,c,m⟩ := closure her D s
  refine ⟨⟨⟨a,fun z q => (c z q).elim And.right id⟩,?_⟩,b⟩
  intro R h t z r
  exact m z (h.2 _ r) (her _ R (fun y q => q.elim (t y) (fun e => e.symm ▸ r)) h.1)

theorem parentLocal (her : hereditary P) (m : node P (x::D) T) :
    localNode P (parent P D T) x T := by
  obtain ⟨p,s⟩ := parentNode her m.1.1 D
  refine ⟨⟨m.1.1,?_⟩,?_⟩
  · intro y a
    exact (List.mem_cons.mp (m.1.2 _ a)).symm.imp_left (fun d => s y ⟨a,d⟩)
  · intro A h
    refine m.2 A ⟨h.1,fun y a => List.mem_cons.mpr ?_⟩
    exact (h.2 y a).symm.imp_right (p.1.2 y)

theorem productive (her : hereditary P) (m : node P D S) (x : V) :
    ∃ T, node P (x::D) T ∧ parent P D T = S := by
  obtain ⟨t,h⟩ := parentNode her m.1.1 (x::D)
  have inc : sub S (parent P (x::D) S) :=
    fun z q => h z ⟨q,List.mem_cons_of_mem _ (m.1.2 z q)⟩
  obtain ⟨p,s⟩ := parentNode her t.1.1 D
  have i : sub S (parent P D (parent P (x::D) S)) :=
    fun z q => s z ⟨inc z q,m.1.2 z q⟩
  exact ⟨_,t,antisym (m.2 _ p.1 i) i⟩

/- A generator supplies the maximal solutions inside S plus one vertex.
   Only this subroutine depends on the class of hereditary structures. -/
abbrev Generator (V : Type) := SetOf V → V → List (SetOf V)
def Valid (P : Family V) (gen : Generator V) :=
  ∀ S, P S → ∀ x, (gen S x).Nodup ∧ ∀ T, T ∈ gen S x ↔ localNode P S x T

noncomputable def children (P : Family V) (gen : Generator V) (D : List V) (x : V)
    (S : SetOf V) :=
  (gen S x).filter (fun T => decide (node P (x::D) T ∧ parent P D T = S))

variable {gen : Generator V}
theorem childIff (her : hereditary P) (g : Valid P gen) (s : node P D S) :
    T ∈ children P gen D x S ↔ node P (x::D) T ∧ parent P D T = S := by
  simp only [children,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply ((g _ s.1.1 x).2 T).mpr
  rw [← h.2]
  exact parentLocal her h.1

theorem nonempty (her : hereditary P) (g : Valid P gen) (s : node P D S) (x : V) :
    ∃ T, T ∈ children P gen D x S := by
  obtain ⟨T,p⟩ := productive her s x
  exact ⟨T,(childIff her g s).mpr p⟩

noncomputable def enumerate (P : Family V) (gen : Generator V) : List V → List (SetOf V)
  | [] => [fun _ => False]
  | x::D => (enumerate P gen D).flatMap (children P gen D x)

theorem exact (her : hereditary P) (empty : P (fun _ => False)) (g : Valid P gen)
    (D : List V) :
    (enumerate P gen D).Nodup ∧ ∀ T, T ∈ enumerate P gen D ↔ node P D T := by
  induction D with
  | nil =>
    refine ⟨by simp [enumerate],fun T => ?_⟩
    simp only [enumerate,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨empty,fun _ h => h.elim⟩,fun _ p _ y h => (List.not_mem_nil (p.2 y h)).elim⟩
    · intro p
      exact antisym (fun y h => (List.not_mem_nil (p.1.2 y h)).elim) (fun _ h => h.elim)
  | cons x D ih =>
    rw [enumerate]
    constructor
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro S h
        exact List.Pairwise.filter _ (g S (((ih.2 _).mp h).1.1) x).1
      · apply List.Pairwise.imp _ ih.1
        intro S R ne T a U b eq
        subst U
        have p := (of_decide_eq_true (List.mem_filter.mp a).2).2
        have q := (of_decide_eq_true (List.mem_filter.mp b).2).2
        exact ne (p.symm.trans q)
    · intro T
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨S,h,w⟩
        exact ((childIff her g ((ih.2 _).mp h)).mp w).1
      · intro h
        have p := (parentNode her h.1.1 D).1
        exact ⟨_,(ih.2 _).mpr p,(childIff her g p).mpr ⟨h,rfl⟩⟩
end PrefixEnum
