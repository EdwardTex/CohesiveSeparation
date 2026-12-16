import CauseTable
namespace CauseOracle
open CauseTable
variable {I J : Type} {B : List I} {k : Nat}

theorem size {X Y : List I} (d : X.Nodup) (s : X ⊆ Y) : X.length ≤ Y.length := by
  classical
  induction X generalizing Y with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have m : x ∈ Y := s (by simp)
    have q : xs ⊆ Y.erase x := by
      intro y h
      have ne : y ≠ x := fun e => a (e ▸ h)
      exact (List.mem_erase_of_ne ne).mpr (s (by simp [h]))
    have r := ih b q
    rw [List.length_erase_of_mem m] at r
    have p : Y.length ≠ 0 := fun z => by
      have e := List.eq_nil_of_length_eq_zero z
      simp [e] at m
    simp only [List.length_cons]
    omega

-- Q is the portion known on all small batches. A may include an
-- existential computation. The additional generators need not be disjoint.
def add (Q : List I → Prop) (A : J → Prop) (G : J → List I) (S : List I) :=
  Q S ∨ ∃ j, A j ∧ G j ⊆ S

theorem positive {Q : List I → Prop} (p : Pos Q) (A : J → Prop) (G : J → List I) :
    Pos (add Q A G) := by
  rintro X Y s (a|⟨j,v,h⟩)
  · exact .inl (p s a)
  · exact .inr ⟨j,v,List.Subset.trans h s⟩

theorem small {Q : List I → Prop} {A : J → Prop} {G : J → List I}
    (big : ∀ j, (G j).Nodup ∧ k < (G j).length) {X : List I} (n : X.length ≤ k) :
    add Q A G X ↔ Q X := by
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨j,_,m⟩
  exact (Nat.not_le_of_lt (big j).2) (Nat.le_trans (size (big j).1 m) n)

theorem cover {Q : List I → Prop} {A : J → Prop} {G : J → List I}
    (p : Pos Q) (short : Enough Q B k)
    (big : ∀ j, (G j).Nodup ∧ k < (G j).length) (sub : ∀ j, G j ⊆ B) :
    Enough (add Q A G) B k ↔ ∀ j, A j → Q (G j) := by
  constructor
  · intro h j a
    obtain ⟨Y,s,n,v⟩ := h _ (sub j) (.inr ⟨j,a,List.Subset.refl _⟩)
    exact p s ((small big n).mp v)
  · intro h X m a
    have u : Q X := by
      rcases a with q|⟨j,d,r⟩
      · exact q
      · exact p r (h j d)
    obtain ⟨Y,b,n,y⟩ := short X m u
    exact ⟨Y,b,n,.inl y⟩

-- The parallel-NP census trick. At the exact number of positive
-- queries, every certified lower approximation equals the answer vector.
theorem census (real : I → Prop) (goal : (I → Prop) → Prop)
    (score : (I → Prop) → Nat)
    (strict : ∀ a, (∀ i, a i → real i) → a ≠ real → score a < score real) :
    goal real ↔ ∃ a, (∀ i, a i → real i) ∧ score real ≤ score a ∧ goal a := by
  constructor
  · exact fun h => ⟨real,fun _ x => x,Nat.le_refl _,h⟩
  · rintro ⟨a,u,n,v⟩
    have eq : a = real := Classical.byContradiction fun ne =>
      (Nat.not_le_of_lt (strict a u ne)) n
    exact eq ▸ v

theorem gap (c : Nat) (accept : Prop) (cert : Nat → Prop)
    (top : cert c ↔ accept) (bounded : ∀ i, cert i → i ≤ c) :
    (∃ i, cert i ∧ ¬ i+1 ≤ c) ↔ accept := by
  constructor
  · rintro ⟨i,h,u⟩
    have v := bounded i h
    have e : i = c := by omega
    exact top.mp (e ▸ h)
  · exact fun a => ⟨c,top.mpr a,by omega⟩

end CauseOracle
