import TwinProduct

/- R a b c says that the first position receives, with neighbours b,c.
   Work on the productive alphabet. -/
namespace UnitSwitch
open Online
variable {A : Type} {R : A → A → A → Prop}

def split (R : A → A → A → Prop) :=
  ∃ a z b w c l n, R a b c ∧ ¬R a w c ∧ R z l n ∧ ¬R a l n

def flat (R : A → A → A → Prop) :=
  ∃ H : A → A → Prop, (∀ a b c, R a b c ↔ H b c) ∧
    ∃ c d, (H c c ∧ ¬H d c) ∨ (¬H c c ∧ H d c)

theorem classify (sym : ∀ a b c, R a b c → R a c b)
    (used : ∀ a, ∃ b c, R a b c) (miss : ¬∀ a b c, R a b c) :
    split R ∨ flat R := by
  classical
  by_cases h : ∃ z a l n, R z l n ∧ ¬R a l n
  · obtain ⟨z,a,l,n,t,u⟩ := h
    obtain ⟨p,q,v⟩ := used a
    by_cases k : R a l q
    · exact .inl ⟨a,z,q,n,l,_,_,sym _ _ _ k,fun f => u (sym _ _ _ f),t,u⟩
    exact .inl ⟨a,z,p,l,q,_,_,v,k,t,u⟩
  obtain ⟨o,_⟩ := Classical.not_forall.mp miss
  have sub : ∀ a b l n, R a l n → R b l n := by
    intro a b l n p
    exact Classical.byContradiction fun r => h ⟨a,b,l,n,p,r⟩
  refine .inr ⟨R o, fun a b c => ⟨sub a o b c,sub o a b c⟩,?_⟩
  apply Classical.byContradiction
  intro none
  have diag : ∀ c d, R o c c ↔ R o d c := by
    intro c d
    exact ⟨fun f => Classical.byContradiction fun g => none ⟨c,d,.inl ⟨f,g⟩⟩,
           fun f => Classical.byContradiction fun g => none ⟨c,d,.inr ⟨g,f⟩⟩⟩
  obtain ⟨p,q,t⟩ := used o
  exact miss fun a b c => sub o a b c ((diag c b).mp ((diag c q).mpr
    (sym _ _ _ ((diag q c).mp ((diag q p).mpr t)))))

-- In both flat cases a spoke, even a placeholder, can only
-- receive from a true switch on the opposite side.
theorem select {H : A → A → Prop} {c d : A}
    (test : (H c c ∧ ¬H d c) ∨ (¬H c c ∧ H d c)) :
    ∃ on off, on ≠ off ∧ H on c ∧ ¬H off c ∧
      ((on = c ∧ off = d) ∨ (on = d ∧ off = c)) := by
  rcases test with ⟨t,u⟩|⟨t,u⟩
  · exact ⟨c,d,fun e => u (e ▸ t),t,u,.inl ⟨rfl,rfl⟩⟩
  exact ⟨d,c,fun e => t (e ▸ u),u,t,.inr ⟨rfl,rfl⟩⟩

variable {d : Nat} {M : Matrix d} {u v : Vec d}

-- Only the switched-on spoke and the opposite switched-on spoke
-- are needed to force a hit. Every live spoke requires the latter.
structure FlatState (M : Matrix d) (u v : Vec d) where
  L : Idx d → Bool → Prop
  R : Idx d → Bool → Prop
  base : Idx d → Idx d → Prop
  ul : ∀ i, L i true → u i
  vr : ∀ j, R j true → v j
  left : ∀ i t, L i t → ∃ j, M i j ∧ base i j ∧ R j true
  right : ∀ j t, R j t → ∃ i, M i j ∧ base i j ∧ L i true
  cross : ∀ i j, base i j → M i j ∧ ∃ t s, L i t ∧ R j s

theorem force (S : FlatState M u v)
    (h : (∃ i t, S.L i t) ∨ (∃ j t, S.R j t) ∨ ∃ i j, S.base i j) : yes M u v := by
  have left : ∀ i t, S.L i t → yes M u v := by
    intro i t p
    obtain ⟨j,_,_,q⟩ := S.left i t p
    obtain ⟨a,m,_,s⟩ := S.right j true q
    exact ⟨a,j,S.ul a s,m,S.vr j q⟩
  rcases h with ⟨i,t,p⟩|⟨j,t,p⟩|⟨i,j,p⟩
  · exact left i t p
  · obtain ⟨i,_,_,q⟩ := S.right j t p
    exact left _ _ q
  obtain ⟨t,_,q,_⟩ := (S.cross i j p).2
  exact left _ _ q

-- With distinct views the guarded alternates are old constants.
-- The same trial works in either writing order, interchanging M
-- and its transpose for a column-local membership query.
def read (M : Matrix d) (u v : Vec d) (i : Idx d) :=
  u i ∧ ∃ j, M i j ∧ v j

theorem product : (∃ i, read M u v i) ↔ yes M u v := by
  constructor
  · rintro ⟨i,h,j,p,q⟩
    exact ⟨i,j,h,p,q⟩
  rintro ⟨i,j,h,p,q⟩
  exact ⟨i,h,j,p,q⟩

theorem column (j : Idx d) (openJ : v j) :
    read (fun a b => M b a) v u j ↔ ∃ i, u i ∧ M i j := by
  constructor
  · rintro ⟨_,i,p,q⟩
    exact ⟨i,q,p⟩
  rintro ⟨i,p,q⟩
  exact ⟨openJ,i,q,p⟩

end UnitSwitch
