import Incidence
import OnlineDAG

namespace TwinBirth
open Incidence Online Cone BlockTools
variable {A W : Type} {G : Graph A W} {k d q : Nat}
  {M : Matrix d} {u v : Vec d}

/-- A support floor and a peeling order certify one uniform level.
    Objects tied in the order are still present when that tier is tested. -/
theorem uniform (tier : A → Nat) (floor : good G k G.obj)
    (cap : ∀ a, G.obj a → ¬Many (k+1) (usable G (fun b => tier a ≤ tier b) a))
    (a : A) (p : G.obj a) (m : Nat) : live G m a ↔ m ≤ k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have off : ∀ i, ∀ b, tier b = i → ¬live G m b := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro b e t
        obtain ⟨obj,w⟩ := greatest b t
        refine cap b obj (weaken (by omega : k+1 ≤ m) (mono ?_ w))
        intro z g
        refine ⟨g.1,g.2.1,fun y r => ?_⟩
        exact Nat.le_of_not_lt fun l => ih (tier y) (e ▸ l) y rfl (g.2.2 _ r)
    exact off _ _ rfl h
  exact fun l => ⟨G.obj,fun b h => ⟨h,weaken l (floor b h).2⟩,p⟩

/-- Baseline neighbours, plus one potential neighbour per selected row. -/
def common (q : Nat) (M : Matrix d) (u : Vec d) (j : Idx d) :
    Fin q ⊕ Idx d → Prop
  | .inl _ => True
  | .inr i => u i ∧ M i j

theorem excess (j : Idx d) :
    Many (q+1) (common q M u j) ↔ ∃ i, u i ∧ M i j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have too : Many (q+1) (fun _ : Fin q => True) := by
      refine mapMany (fun x i => x = Sum.inl i) ?_ (fun _ _ _ a b => a.trans b.symm) h
      rintro (i|i) t
      · exact ⟨i,trivial,rfl⟩
      exact (no ⟨i,t⟩).elim
    exact Nat.not_succ_le_self q (finite _ too)
  rintro ⟨i,t⟩
  have base : Many q (fun x : Fin q ⊕ Idx d => ∃ b, x = Sum.inl b) :=
    ⟨Sum.inl,fun a => ⟨a,rfl⟩,fun _ _ e => Sum.inl.inj e⟩
  refine mono ?_ (addOne (.inr i) base (by simp))
  rintro _ (rfl|⟨b,rfl⟩)
  · exact t
  exact trivial

theorem answer (q : Nat) :
    (∃ j, v j ∧ Many (q+1) (common q M u j)) ↔ yes M u v := by
  simp only [excess]
  constructor
  · rintro ⟨j,b,i,a,h⟩
    exact ⟨i,j,a,h,b⟩
  rintro ⟨i,j,a,h,b⟩
  exact ⟨j,b,i,a,h⟩

end TwinBirth
