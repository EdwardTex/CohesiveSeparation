import LinkKernel
import LinkLift

namespace LinkQuery
open LinkCopy LinkRows LinkKernel DeltaFamily
variable {V : Type} {F G H : Shadow V} {ρ f : V → V} {x r : V} {k : Nat}

/-- Trace a final seed backwards, taking its image at each step.
    In this order the shadows can be replayed forwards. -/
inductive Trace (F : Shadow V) : Shadow V → (V → V) → Prop
  | start : Trace F F id
  | step {G : Shadow V} {ρ : V → V} {H : Shadow V} {f : V → V} {x r : V} : Trace F G ρ → Edit G H f x r → second H x r → Trace F H (ρ ∘ f)

theorem invariant (t : Trace F G ρ) :
    Pull F G ρ ∧ (∀ i, F.mem i → G.mem i) ∧ moved G ρ ∧ rigid F ρ := by
  induction t with
  | start =>
    exact ⟨⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩,fun _ h => h,
      fun _ _ h => (h rfl).elim,first _⟩
  | @step G ρ H f x r _ e s ih =>
    obtain ⟨p,l,m,d⟩ := ih
    refine ⟨compose p e,?_,LinkCopy.advance e m,LinkRows.advance p e s d⟩
    intro i h
    exact e.keepMem _ (l _ h)

def alone (F : Shadow V) (i : V) :=
  F.mem i ∧ ∀ j, F.mem j → closed F i = closed F j → i=j

theorem fixed (t : Trace F G ρ) (i : V) (u : F.mem i) (n : ¬alone F i) :
    uniqueAt ρ i := by
  apply Classical.byContradiction
  intro h
  exact n ⟨u,fun j _ e => Classical.byContradiction fun g =>
    h ((invariant t).2.2.2 i j g e)⟩

/-- The initial singletons of any small final link inject into a finite
    space depending only on its maximal-face budget. -/
theorem encode (t : Trace F G ρ) (c : Cover G k) :
    ∃ key : V → Code k, ∀ i j, alone F i → alone F j → key i = key j → i=j := by
  obtain ⟨p,l,m,_⟩ := invariant t
  exact ⟨code F c ρ,fun i j a b e =>
    a.2 j b.1 (recover p m c l (l _ a.1) (l _ b.1) e)⟩

theorem overflow (t : Trace F G ρ)
    (h : ∀ key : V → Code k, ∃ i j, alone F i ∧ alone F j ∧ key i = key j ∧ i ≠ j) :
    ¬Nonempty (Cover G k) := by
  rintro ⟨c⟩
  obtain ⟨key,d⟩ := encode t c
  obtain ⟨i,j,a,b,e,n⟩ := h key
  exact n (d i j a b e)

end LinkQuery
