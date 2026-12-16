import FrozenOrder
import Keyed

/- One peeling order, many simultaneous tests. A profile can contain
   different clique orders. The same increasing test is used at every object. -/
namespace FrozenSpectrum
open DeltaFamily FaceSlice
variable {A I : Type}

abbrev Profile (I : Type) := I → Nat
def below (a b : Profile I) := ∀ i, a i ≤ b i
def increasing (P : Profile I → Prop) := ∀ a b, below a b → P a → P b

structure System (A I : Type) where
  obj : SetOf A
  score : SetOf A → A → Profile I
  up : ∀ S T, sub S T → ∀ x, below (score S x) (score T x)

def good (G : System A I) (P : Profile I → Prop) (S : SetOf A) :=
  ∀ x, S x → G.obj x ∧ P (G.score S x)

def live (G : System A I) (P : Profile I → Prop) (x : A) :=
  ∃ S, good G P S ∧ S x

variable {G H : System A I} {P : Profile I → Prop} {a : Profile I}
  {B : SetOf A} {x : A} {rank : A → Nat}

theorem greatest (up : increasing P) : good G P (live G P) := by
  rintro x ⟨S,h,p⟩
  exact ⟨(h x p).1,up _ _ (G.up S _ (fun y q => ⟨S,h,q⟩) x) (h x p).2⟩

-- If the test fails at the cap, the first retained marked object
-- cannot meet the test. Unmarked objects need no upper certificate.
def order (G : System A I) (B : SetOf A) (rank : A → Nat) (a : Profile I) :=
  ∀ x, G.obj x → B x →
    below (G.score (fun y => G.obj y ∧ (B y → rank x ≤ rank y)) x) a

theorem remove (o : order G B rank a) (up : increasing P) (no : ¬P a)
    {S : SetOf A} (h : good G P S) : ∀ x, S x → ¬B x := by
  have peel : ∀ n, ∀ x, S x → B x → n ≤ rank x := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ n ih =>
      intro x p b
      by_cases z : rank x = n
      · have tail : sub S (fun y => G.obj y ∧ (B y → rank x ≤ rank y)) :=
          fun y q => ⟨(h y q).1,fun c => z.symm ▸ ih y q c⟩
        have v := up _ _ (G.up _ _ tail x) (h x p).2
        exact (no (up _ _ (o x (h x p).1 b) v)).elim
      have := ih x p b
      omega
  exact fun x p b => Nat.not_succ_le_self _ (peel (rank x+1) x p b)

theorem upper (o : order G B rank a) (up : increasing P) (b : B x)
    (l : live G P x) : P a :=
  Classical.byContradiction fun n => remove o up n (greatest up) x l b

theorem lower (up : increasing P) {S : SetOf A} (p : S x)
    (h : ∀ y, S y → G.obj y ∧ below a (G.score S y)) (yes : P a) :
    live G P x :=
  ⟨S,fun y m => ⟨(h y m).1,up _ _ (h y m).2 yes⟩,p⟩

theorem exactProfile (o : order G B rank a) (up : increasing P) (b : B x)
    {S : SetOf A} (p : S x) (h : ∀ y, S y → G.obj y ∧ below a (G.score S y)) :
    live G P x ↔ P a :=
  ⟨upper o up b,lower up p h⟩

-- At higher tests the residual graph after deleting B is unchanged.
def sameOutside (G H : System A I) (B : SetOf A) :=
  ∀ S, (∀ y, S y → ¬B y) → ∀ x, S x →
    (G.obj x ↔ H.obj x) ∧ G.score S x = H.score S x

theorem exterior {next : A → Nat} (o : order G B rank a) (w : order H B next a)
    (up : increasing P) (no : ¬P a) (eq : sameOutside G H B) :
    live G P x ↔ live H P x := by
  constructor
  · rintro ⟨S,h,m⟩
    refine ⟨S,fun y p => ?_,m⟩
    have z := eq S (remove o up no h) y p
    exact ⟨z.1.mp (h y p).1,z.2 ▸ (h y p).2⟩
  · rintro ⟨S,h,m⟩
    refine ⟨S,fun y p => ?_,m⟩
    have z := eq S (remove w up no h) y p
    exact ⟨z.1.mpr (h y p).1,z.2.symm ▸ (h y p).2⟩

theorem promote {F : Profile I → Nat}
    (mono : ∀ a b, below a b → F a ≤ F b)
    (strict : ∀ a b, (∀ i, a i < b i) → F a < F b)
    (cap : below (G.score G.obj x) a)
    {S : SetOf A} (p : S x) (h : ∀ y, S y → H.obj y ∧ ∀ i, a i < H.score S y i) :
    ¬live G (fun c => F a < F c) x ∧ live H (fun c => F a < F c) x := by
  constructor
  · rintro ⟨T,g,m⟩
    have z := G.up T G.obj (fun y q => (g y q).1) x
    exact Nat.not_lt.mpr (mono _ _ (fun i => Nat.le_trans (z i) (cap i))) (g x m).2
  · exact ⟨S,fun y q => ⟨(h y q).1,strict _ _ (h y q).2⟩,p⟩

theorem squareGain {m : Nat} (k : I → Nat) (lo : 3 ≤ m)
    (p : ∀ i, 0 < k i) (h : ∀ i, 2 * k i ≤ m) :
    ∀ i, bin m (k i) < FrozenOrder.square (m-3) (k i) :=
  fun i => FrozenOrder.scan (h i) lo (p i)

end FrozenSpectrum
