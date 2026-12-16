import MenuShift

namespace MenuWeight
open MenuShift

variable {X I U : Type} {M : Menu X I} {P : X → Prop} {r k : Nat}

-- Agreement of all available observations persists through every transcript.
theorem indistinguishable {S : X → Prop} {x y : X}
    (plan : decideIn M P r k S) (hx : S x) (hy : S y)
    (same : ∀ i, M.same i x x ∧ M.same i x y) : P x ↔ P y := by
  induction r generalizing k S with
  | zero => exact plan x hx y hy
  | succ r ih =>
    rcases plan with f | ⟨i, _, next⟩
    · exact f x hx y hy
    · exact ih (next x hx) ⟨hx,(same i).1⟩ ⟨hy,(same i).2⟩

-- Valid words of weight n carry an address. A collision has no address.
def target (w : X → Nat) (n : Nat) (addr : X → Option U) (F : U → Prop) (x : X) :=
  n ≤ w x ∧ ∀ u, addr x = some u → F u

theorem dichotomy {w : X → Nat} {n : Nat} {addr : X → Option U} {F : U → Prop}
    (valid : ∀ u, ∃ x, w x = n ∧ addr x = some u)
    (collision : ∃ x, w x = n ∧ addr x = none)
    (invariant : ∀ i x y, w x = w y → M.same i x y)
    (probe : ∃ i, M.cost i = 1 ∧ ∀ x y, M.same i x y → (n ≤ w x ↔ n ≤ w y)) :
    decideIn M (target w n addr F) (r+1) (k+1) (fun _ => True) ↔ ∀ u, F u := by
  constructor
  · intro plan u
    obtain ⟨x,e,a⟩ := collision
    obtain ⟨y,d,b⟩ := valid u
    have eq := indistinguishable (x := x) (y := y) plan trivial trivial
      (fun i => ⟨invariant i x x rfl, invariant i x y (e.trans d.symm)⟩)
    exact (eq.mp ⟨Nat.le_of_eq e.symm,fun v h => by rw [a] at h; contradiction⟩).2 u b
  · intro h
    obtain ⟨i,c,read⟩ := probe
    right
    refine ⟨i,by omega,fun x _ => leaf ?_⟩
    intro y a z b
    have eq := (read x y a.2).symm.trans (read x z b.2)
    exact ⟨fun p => ⟨eq.mp p.1,fun u _ => h u⟩,fun p => ⟨eq.mpr p.1,fun u _ => h u⟩⟩

end MenuWeight
