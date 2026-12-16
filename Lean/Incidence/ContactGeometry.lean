import UniformSeal
import ContactTest

namespace ContactGeometry
open HyperTriangle UniformSeal DeltaFamily

variable {V : Type} {D A B C : SetOf V} {x y : V}

def single (B C : SetOf V) := ∃ x, B x ∧ C x ∧ ∀ z, B z → C z → z = x

theorem mixed (a : arm D A x) (b : arm D B y)
    (c : sub C D) (h : tri A B C) :
    x ≠ y ∧ single A C ∧ single B C := by
  obtain ⟨m,⟨v,f,g⟩,⟨w,r,s⟩,no⟩ := h
  have p : C x := a.2 v (c _ g) f ▸ g
  have q : C y := b.2 w (c _ s) r ▸ s
  exact ⟨fun eq => no ⟨x,a.1,eq.symm ▸ b.1,p⟩,
    ⟨x,a.1,p,fun z t u => a.2 z (c _ u) t⟩,
    ⟨y,b.1,q,fun z t u => b.2 z (c _ u) t⟩⟩

theorem mixedIff (a : arm D A x) (b : arm D B y) (c : sub C D) :
    tri A B C ↔ x ≠ y ∧ meet A B ∧ C x ∧ C y := by
  constructor
  · intro t
    have e := (mixed a b c t).1
    exact ⟨e,t.1,(booster a b e t.1 c).mp t⟩
  rintro ⟨e,m,l,r⟩
  exact (booster a b e m c).mpr ⟨l,r⟩

-- Gluing two record systems along an interface. Every record
-- containing an outside point meets the inside in at most one point.
def interface (D : SetOf V) (P : Family V) :=
  ∀ E, P E → ∀ z, E z → ¬D z → ∀ x y, E x → D x → E y → D y → x = y

theorem inside (P : Family V) (sep : interface D P)
    (dx : D x) (dy : D y) (ne : x ≠ y)
    (cover : ∀ z, A z → ∃ E, P E ∧ E x ∧ E y ∧ E z) : sub A D := by
  intro z hz
  obtain ⟨E,p,l,r,t⟩ := cover z hz
  exact Classical.byContradiction fun out => ne (sep E p z t out x y l dx r dy)

theorem fewer (p : Nat) (g : Fin (p+1) → Fin p)
    (inj : ∀ i j, g i = g j → i = j) : False := by
  induction p with
  | zero => exact Fin.elim0 (g 0)
  | succ p ih =>
    let a := g 0
    let v := fun i : Fin (p+1) => (g i.succ).val
    have ne : ∀ i, v i ≠ a.val := by
      intro i eq
      have h := inj i.succ 0 (Fin.ext eq)
      have h' := congrArg Fin.val h
      simp at h'
    let k := fun i => if v i < a.val then v i else v i - 1
    have b : ∀ i, k i < p := by
      intro i
      have := ne i
      have hi : v i < p+1 := (g i.succ).isLt
      unfold k
      split <;> omega
    apply ih (fun i => ⟨k i,b i⟩)
    intro i j e
    have eq : k i = k j := congrArg Fin.val e
    have hi := ne i
    have hj := ne j
    have u : v i = v j := by
      unfold k at eq
      split at eq <;> split at eq <;> omega
    exact Fin.succ_inj.mp (inj i.succ j.succ (Fin.ext u))

-- A complete transversal cannot contain a face on p+1 points.
-- Each omitted position would leave an injective list of colours.
theorem transversal {X : Type} (S : X → Prop) (color : X → Fin p)
    (pairs : ∀ i j, S i → S j → color i = color j → i = j)
    (f : Fin (p+1) → X) (mem : ∀ i, S (f i)) (inj : ∀ i j, f i = f j → i = j)
    : False :=
  fewer p (fun i => color (f i))
    (fun i j e => inj i j (pairs _ _ (mem i) (mem j) e))

end ContactGeometry
