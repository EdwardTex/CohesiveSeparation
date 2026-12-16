import FrozenSpectrum

/- A projection certificate independent of the particular joint test.
   The lift includes the entire background. Restriction can only
   increase the available principal scores. -/
namespace AnchorSpectrum
open DeltaFamily FrozenSpectrum
variable {A B I : Type}

def extend (e : A → B) (bg : SetOf B) (S : SetOf A) : SetOf B :=
  fun y => bg y ∨ ∃ x, S x ∧ e x = y

structure Certificate (G : System A I) (H : System B I) (e : A → B)
    (bg : SetOf B) (cap : Profile I) (rank : B → Nat) : Prop where
  obj : ∀ x, H.obj (e x) ↔ G.obj x
  outside : ∀ y, bg y → H.obj y ∧ below cap (H.score bg y)
  raw : ∀ x, G.obj x → below (G.score G.obj x) cap
  down : ∀ T, sub T H.obj → ∀ x, T (e x) →
    below (H.score T (e x)) (G.score (T ∘ e) x)
  up : ∀ S, sub S G.obj → ∀ x, S x →
    below (G.score S x) (H.score (extend e bg S) (e x))
  peel : order H (fun _ => True) rank cap

variable {G : System A I} {H : System B I} {e : A → B}
    {bg : SetOf B} {cap : Profile I} {rank : B → Nat}
    {P : Profile I → Prop} (c : Certificate G H e bg cap rank)
include c

theorem background (mono : increasing P) {y : B} (b : bg y) :
    live H P y ↔ P cap :=
  exactProfile c.peel mono trivial b c.outside

theorem restrict (mono : increasing P) {T} (g : good H P T) :
    good G P (T ∘ e) := by
  intro x h
  have p := g (e x) h
  exact ⟨(c.obj x).mp p.1, mono _ _ (c.down T (fun y m => (g y m).1) x h) p.2⟩

theorem liftSet (mono : increasing P) {S} (g : good G P S) {x} (h : S x) :
    good H P (extend e bg S) := by
  have subS : sub S G.obj := fun y m => (g y m).1
  have yes := mono _ _ (c.raw x (subS x h)) (mono _ _ (G.up _ _ subS x) (g x h).2)
  rintro y (b | ⟨z,m,rfl⟩)
  · have out := c.outside y b
    have incl : sub bg (extend e bg S) := fun _ a => Or.inl a
    exact ⟨out.1,mono _ _ (H.up _ _ incl y) (mono _ _ out.2 yes)⟩
  · exact ⟨(c.obj z).mpr (subS z m), mono _ _ (c.up S subS z m) (g z m).2⟩

theorem project (mono : increasing P) (x : A) :
    live H P (e x) ↔ live G P x := by
  constructor
  · rintro ⟨T,g,h⟩
    exact ⟨_, restrict c mono g, h⟩
  · rintro ⟨S,g,h⟩
    exact ⟨_, liftSet c mono g h, Or.inr ⟨x,h,rfl⟩⟩

end AnchorSpectrum
