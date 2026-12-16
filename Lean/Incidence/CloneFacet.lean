import Incidence

namespace CloneFacet
open DeltaFamily Cone Incidence
variable {V A W : Type} {P : Family V} {E S : SetOf V} {x : V}

/-- Every extension through x has a fresh alternative outside x. -/
def backup (P : Family V) (x : V) :=
  ∀ T, P T → T x → ∃ y, ¬T y ∧ P (put (drop T x) y)

def restrictToOthers (P : Family V) (x : V) : Family V := fun S => P S ∧ ¬S x

theorem keep (b : backup P x) (s : ¬S x) :
    maximal (restrictToOthers P x) S ↔ maximal P S := by
  refine ⟨fun p => ⟨p.1.1,?_⟩,fun p => ⟨⟨p.1,s⟩,fun _ t => p.2 _ t.1⟩⟩
  intro T q m
  by_cases a : T x
  · obtain ⟨y,n,r⟩ := b _ q a
    have k := p.2 _ ⟨r,fun v => v.elim (fun i => i.2 rfl) (fun e => n (e ▸ a))⟩
      (fun z t => .inl ⟨m _ t,fun e => s (e ▸ t)⟩) y (.inr rfl)
    exact (n (m y k)).elim
  exact p.2 _ ⟨q,a⟩ m

theorem localized (b : backup P x) (e : E x)
    (l : loss P E S) : S x := by
  apply Classical.byContradiction
  intro n
  exact l.2 ((keep b n).mp ⟨⟨l.1.1.1,n⟩,fun T q =>
    l.1.2 T ⟨q.1,fun a => q.2 (a x e)⟩⟩)

theorem zero (b : ∀ x, E x → backup P x) : ¬loss P E S :=
  fun l => l.1.1.2 (fun x e => localized (b x e) e l)

/-- A local certificate for two levels. Thin objects have low raw support.
    The remaining induced system also has bounded support. -/
structure Levels (G : Graph A W) (low thin : SetOf A) (n m : Nat) : Prop where
  order : n ≤ m
  floor : good G n G.obj
  high : good G m (fun a => G.obj a ∧ ¬low a)
  small : ∀ a, low a → ¬Many (n+1) (usable G G.obj a)
  raw : ∀ a, thin a → ¬Many (m+1) (usable G G.obj a)
  rest : ∀ a, G.obj a → ¬thin a →
    ¬Many (m+1) (usable G (fun y => G.obj y ∧ ¬thin y) a)

variable {G H : Graph A W} {low thin : SetOf A} {n m k : Nat} {a : A}

theorem count {T : SetOf A} (s : sub (live G k) T) (p : live G k a) :
    Many k (usable G T a) :=
  BlockTools.mono (fun _ q => ⟨q.1,q.2.1,fun _ u => s _ (q.2.2 _ u)⟩) (greatest a p).2

theorem exact (u : Levels G low thin n m) (e : G.obj a) :
    live G k a ↔ k ≤ n ∨ (¬low a ∧ k ≤ m) := by
  constructor
  · intro p
    have obj : sub (live G k) G.obj := fun _ q => (greatest _ q).1
    by_cases l : k ≤ n
    · exact .inl l
    refine .inr ⟨fun b => u.small a b (BlockTools.weaken (by omega) (count obj p)),?_⟩
    apply Nat.le_of_not_gt
    intro z
    have clean : sub (live G k) (fun y => G.obj y ∧ ¬thin y) :=
      fun y q => ⟨obj y q,fun t => u.raw _ t (BlockTools.weaken z (count obj q))⟩
    exact u.rest _ e (clean a p).2 (BlockTools.weaken z (count clean p))
  rintro (b|⟨q,b⟩)
  · exact ⟨G.obj,fun y p => ⟨p,BlockTools.weaken b (u.floor y p).2⟩,e⟩
  exact ⟨_,fun y p => ⟨p.1,BlockTools.weaken b (u.high y p).2⟩,e,q⟩

theorem frozen (i : Levels G low thin n m) (j : Levels H low thin n m)
    (p : G.obj a) (q : H.obj a) : live G k a ↔ live H k a :=
  (exact i p).trans (exact j q).symm

end CloneFacet
