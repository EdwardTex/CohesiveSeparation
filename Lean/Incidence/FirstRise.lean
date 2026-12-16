import RootPeel

/- Fast dependencies stay in a component. Strict dependencies only
   look down. A lower estimate need only recover the first changed
   layer to decide whether there was any promotion. -/
namespace FirstRise
open RootPeel DeltaFamily
variable {A : Type}

structure System (A : Type) where
  rank : A → Nat
  test : SetOf A → SetOf A → SetOf A
  mono : ∀ {P Q S T}, sub P Q → sub S T → sub (test P S) (test Q T)
  down : ∀ {P Q S T x}, test P S x →
    (∀ y, rank y ≤ rank x → P y → Q y) →
    (∀ y, rank y < rank x → S y → T y) → test Q T x

variable (G : System A)
def full := gfp (fun S => G.test S S)
def trial (B : SetOf A) := gfp (fun S => G.test S B)

theorem valid : sub (full G) (G.test (full G) (full G)) :=
  sound (F := fun S => G.test S S) (fun h => G.mono h h)

variable {G} {B gain : SetOf A}

theorem safe (le : sub B (full G)) : sub (trial G B) (full G) := by
  rintro x ⟨S,h,p⟩
  refine ⟨union S (full G),?_,.inl p⟩
  rintro y (q|q)
  · exact G.mono (fun _ m => .inl m) (fun a m => .inr (le a m)) y (h y q)
  exact G.mono (fun _ m => .inr m) (fun _ m => .inr m) y (valid G y q)

theorem earliest {n : Nat}
    (known : ∀ y, G.rank y < n → full G y → B y) :
    ∀ x, G.rank x ≤ n → full G x → trial G B x := by
  intro x r p
  refine ⟨fun z => G.rank z ≤ n ∧ full G z,?_,r,p⟩
  rintro z ⟨m,q⟩
  exact G.down (valid G z q)
    (fun y j k => ⟨Nat.le_trans j m,k⟩)
    (fun y j => known y (Nat.lt_of_lt_of_le j m))

theorem detect (le : sub B (full G))
    (miss : ∀ y, full G y → ¬B y → ∃ z, gain z ∧ full G z ∧ G.rank z ≤ G.rank y) :
    (∃ x, gain x ∧ full G x) ↔ ∃ x, gain x ∧ trial G B x := by
  constructor
  · rintro ⟨x,h,p⟩
    suffices ∀ n, ∀ a, G.rank a = n → gain a → full G a →
        ∃ b, gain b ∧ trial G B b from this _ x rfl h p
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a e u v
      by_cases t : ∀ y, G.rank y < n → full G y → B y
      · exact ⟨a,u,earliest t a (Nat.le_of_eq e) v⟩
      obtain ⟨y,k⟩ := Classical.not_forall.mp t
      have m : G.rank y < n := Classical.byContradiction fun z => k fun q => (z q).elim
      have w : full G y := Classical.byContradiction fun z => k fun _ q => (z q).elim
      obtain ⟨b,i,j,l⟩ := miss y w (fun q => k fun _ _ => q)
      exact ih _ (Nat.lt_of_le_of_lt l m) b rfl i j
  rintro ⟨x,h,p⟩
  exact ⟨x,h,safe le x p⟩

-- Only the inserted record lacks an old membership bit. A peer
-- of the same rank reads its bit in the post-state.
theorem proxy {old : SetOf A} {e y : A} (ne : y ≠ e)
    (same : G.rank y = G.rank e) (eq : full G y ↔ full G e)
    (keep : sub old (full G)) :
    (∃ x, (x ≠ e ∧ ¬old x) ∧ full G x) ↔
    ∃ x, (x ≠ e ∧ ¬old x) ∧ trial G (fun a => old a ∨ (a = e ∧ old y)) x := by
  apply detect
  · rintro a (p|⟨rfl,q⟩)
    · exact keep a p
    exact eq.mp (keep y q)
  intro a p n
  by_cases h : a = e
  · subst a
    exact ⟨y,⟨ne,fun q => n (.inr ⟨rfl,q⟩)⟩,eq.mpr p,Nat.le_of_eq same⟩
  exact ⟨a,⟨h,fun q => n (.inl q)⟩,p,Nat.le_refl _⟩

end FirstRise
