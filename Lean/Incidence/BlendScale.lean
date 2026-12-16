import Std

namespace BlendScale

-- Each paid pair contributes one copy of G. The remaining interactions
-- of a backup are bounded by noise. A missing pair costs a full copy.
theorem cutoff {paid G noise T : Nat} (pos : 0 < paid)
    (gap : noise < G) (base : paid*G < T) :
    (paid-1)*G + noise < T := by
  have h : paid*G = (paid-1)*G + G := by
    calc
      _ = (paid-1+1)*G := by rw [Nat.sub_add_cancel pos]
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  omega

theorem detects {paid G extra T : Nat} {live : Prop}
    (base : paid*G < T)
    (absent : ¬live → extra = 0)
    (enough : live → T-paid*G ≤ extra) :
    T ≤ paid*G+extra ↔ live := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro miss
    have := absent miss
    omega
  · intro h
    have := enough h
    omega

-- The same pair of contact roots in two separate cliques. A choice
-- on each side can be recovered from the unordered pair by its root.
variable {V : Type}
def samePair (a b c d : V → Prop) :=
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem oriented {a b c d : V → Prop} {x : V} (hx : a x) (no : ¬ d x)
    (eq : samePair a b c d) : a = c ∧ b = d := by
  exact eq.resolve_right (fun h => no (h.1 ▸ hx))

def tri (a b c : V → Prop) :=
  (∃ x, a x ∧ b x) ∧ (∃ x, b x ∧ c x) ∧ (∃ x, a x ∧ c x) ∧
  ¬ ∃ x, a x ∧ b x ∧ c x

theorem roots {a b c : V → Prop} {x y z : V}
    (ab : ∀ t, a t → b t → t = x)
    (bc : ∀ t, b t → c t → t = y)
    (ac : ∀ t, a t → c t → t = z)
    (diff : x ≠ y) :
    tri a b c ↔ (a x ∧ b x) ∧ (b y ∧ c y) ∧ (a z ∧ c z) := by
  constructor
  · rintro ⟨⟨i,h,k⟩,⟨j,l,m⟩,⟨u,r,s⟩,_⟩
    exact ⟨ab i h k ▸ (show a i ∧ b i from ⟨h,k⟩),
           bc j l m ▸ (show b j ∧ c j from ⟨l,m⟩),
           ac u r s ▸ (show a u ∧ c u from ⟨r,s⟩)⟩
  · rintro ⟨h,k,l⟩
    refine ⟨⟨x,h⟩,⟨y,k⟩,⟨z,l⟩,?_⟩
    rintro ⟨i,r,s,t⟩
    exact diff ((ab i r s).symm.trans (bc i s t))

theorem single {a b c : V → Prop} {x : V}
    (ab : ∀ t, a t → b t → t = x)
    (ac : ∀ t, a t → c t → t = x) : ¬ tri a b c := by
  rintro ⟨⟨i,h,k⟩,_,⟨j,l,m⟩,bad⟩
  have eq := (ac j l m).trans (ab i h k).symm
  exact bad ⟨i,h,k,eq ▸ m⟩

end BlendScale
