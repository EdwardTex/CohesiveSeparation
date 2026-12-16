import FacetFreeze

namespace ContactPeel
open FacetFreeze FacetGate
variable {X I : Type} (L : Layer X I) (R : (I → Nat) → Prop)

def Isotone := ∀ S T : X → Prop, (∀ x, S x → T x) → ∀ x, below (L.count S x) (L.count T x)

-- rank 0 = arms with a right root, 1 = arms with a left root,
-- 2 = connectors and 3 = original records.
def tailSet (rank : X → Nat) (n : Nat) (x : X) := L.obj x ∧ n ≤ rank x

theorem eliminate (mono : monotone R) (inc : Isotone L)
    (rank : X → Nat) (T : I → Nat)
    (upper : ∀ x, L.obj x → below (L.count (tailSet L rank (rank x)) x) T)
    (bad : ¬R T) {S : X → Prop} (v : valid L R S)
    (n : Nat) : ∀ x, S x → n ≤ rank x := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro x h
    have := ih x h
    by_cases e : n = rank x
    · have sub : ∀ y, S y → tailSet L rank (rank x) y :=
        fun y hy => ⟨(v y hy).1,e ▸ ih y hy⟩
      have le := inc _ _ sub x
      have bound := upper x (v x h).1
      exact (bad (mono _ _ (fun i => Nat.le_trans (le i) (bound i)) (v x h).2)).elim
    omega

theorem uniform (mono : monotone R) (inc : Isotone L)
    (rank : X → Nat) (T : I → Nat)
    (lower : ∀ x, L.obj x → below T (L.count L.obj x))
    (upper : ∀ x, L.obj x → below (L.count (tailSet L rank (rank x)) x) T)
    (x : X) : kept L R x ↔ L.obj x ∧ R T := by
  constructor
  · rintro ⟨S,v,h⟩
    refine ⟨(v x h).1,Classical.byContradiction (fun bad => ?_)⟩
    exact Nat.not_succ_le_self _ (eliminate L R mono inc rank T upper bad v (rank x + 1) x h)
  rintro ⟨hx,ok⟩
  exact ⟨L.obj,fun y hy => ⟨hy,mono _ _ (lower y hy) ok⟩,hx⟩

-- If the pure p-edge vector at the Y vertices fails, the auxiliary
-- points disappear. Validity then tests exactly the original system.
theorem restrict (base : X → Prop) (M : Layer X I)
    (kill : ∀ S, valid L R S → ∀ x, S x → base x)
    (orig : ∀ x, M.obj x → base x)
    (same : ∀ S, (∀ x, S x → base x) → ∀ x, S x →
      (L.obj x ↔ M.obj x) ∧ L.count S x = M.count S x)
    (x : X) : kept L R x ↔ kept M R x :=
  residual L M R (fun y => ¬base y)
    (fun S h y hy n => n (kill S h y hy))
    (fun _ h y hy n => n (orig y (h _ hy).1))
    (fun S sub => same S (fun y hy => Classical.byContradiction (sub y hy))) x

end ContactPeel
