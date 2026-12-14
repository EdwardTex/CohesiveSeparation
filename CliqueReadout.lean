import Flat
open Flat Layers
namespace CliqueReadout
variable {V : Type} {G H : Rel V} {D : List V}

-- Complete a clique by scanning a finite list of candidates.
theorem extendScan (sym : Sym G) (D : List V) (S : V → Prop) (c : IsClique G S) :
    ∃ T, IsClique G T ∧ (∀ x, S x → T x) ∧
      ∀ x ∈ D, (∀ y, T y → x ≠ y → G x y = true) → T x := by
  induction D generalizing S with
  | nil => exact ⟨S,c,fun _ h => h,by simp⟩
  | cons z D ih =>
    by_cases a : ∀ y, S y → z ≠ y → G z y = true
    · let U := fun y => y=z ∨ S y
      have k : IsClique G U := by
        rintro i (rfl|p) j (rfl|q) n
        · contradiction
        · exact a j q n
        · exact (sym _ _).trans (a _ p (Ne.symm n))
        · exact c i p j q n
      obtain ⟨T,b,m,t⟩ := ih U k
      refine ⟨T,b,fun y s => m y (.inr s),?_⟩
      intro x hx e
      rcases List.mem_cons.mp hx with rfl|u
      · exact m _ (.inl rfl)
      exact t x u e
    · obtain ⟨T,b,m,t⟩ := ih S c
      refine ⟨T,b,m,?_⟩
      intro x hx e
      rcases List.mem_cons.mp hx with rfl|u
      · exact (a (fun y h => e y (m y h))).elim
      exact t x u e

theorem edge (sym : Sym G) (all : ∀ z, z ∈ D) {x y : V} (ne : x ≠ y) :
    G x y = true ↔ ∃ S, MaxOn G D S ∧ S x ∧ S y := by
  constructor
  · intro e
    have h : IsClique G (fun z => z=x ∨ z=y) := by
      rintro i (rfl|rfl) j (rfl|rfl) n <;> first | contradiction | exact e | exact (sym _ _).trans e
    obtain ⟨T,b,m,t⟩ := extendScan sym D _ h
    exact ⟨T,⟨b,fun z _ => all z,t⟩,m _ (.inl rfl),m _ (.inr rfl)⟩
  · rintro ⟨S,h,a,b⟩
    exact h.1 x a y b ne

theorem recover (sg : Sym G) (sh : Sym H)
    (ig : ∀ z, G z z = false) (ih : ∀ z, H z z = false)
    (all : ∀ z, z ∈ D) (same : ∀ S, MaxOn G D S ↔ MaxOn H D S) : G = H := by
  funext x y
  by_cases h : x=y
  · subst y; rw [ig,ih]
  apply Bool.eq_iff_iff.mpr
  rw [edge sg all h,edge sh all h]; simp only [same]

theorem labels (sg : Sym G) (sh : Sym H)
    (ig : ∀ z, G z z = false) (ih : ∀ z, H z z = false)
    (all : ∀ z, z ∈ D) (same : ∀ S, MaxOn G D S ↔ MaxOn H D S)
    (k t : Nat) (x y : V) :
    (Member D G k x ↔ Member D H k x) ∧ (InUnd D t G x y ↔ InUnd D t H x y) := by
  rw [recover sg sh ig ih all same]; simp
#print axioms recover
#print axioms labels
end CliqueReadout
