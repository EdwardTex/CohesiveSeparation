import KeyChain

/- The co-receiver relation is symmetric only in its first two slots.
   Vertices related by an even walk, rather than the whole component,
   compete for a representative. -/
namespace PairClass
open KeyChain
variable {A : Type} {T : A → A → A → Prop} {a b c : A}

def swap (T : A → A → A → Prop) :=
  ∀ a b z, T a b z → T b a z

def group (T : A → A → A → Prop) (a b : A) := a = b ∨ meet T a b

theorem join (s : swap T) (h : chain T) (u : meet T a b) (v : meet T b c) :
    meet T a c := by
  obtain ⟨p,⟨i,x⟩,⟨j,y⟩⟩ := u
  obtain ⟨q,⟨k,z⟩,⟨l,t⟩⟩ := v
  rcases h p q ⟨b,⟨j,s _ _ _ y⟩,⟨k,s _ _ _ z⟩⟩ with r|r
  · exact ⟨q,⟨i,r _ _ x⟩,⟨l,t⟩⟩
  exact ⟨p,⟨i,x⟩,⟨l,r _ _ t⟩⟩

theorem classes (s : swap T) (h : chain T) : Equivalence (group T) := by
  constructor
  · exact fun _ => Or.inl rfl
  · rintro _ _ (rfl|⟨p,x,y⟩)
    · exact .inl rfl
    exact .inr ⟨p,y,x⟩
  rintro _ _ _ (rfl|m) u
  · exact u
  rcases u with rfl|n
  · exact .inr m
  exact .inr (join s h m n)

theorem ordered (h : chain T) (g : group T a b) : sub T a b ∨ sub T b a := by
  rcases g with rfl|m
  · exact .inl (fun _ _ y => y)
  exact h _ _ m

theorem improve (s : swap T) (up : sub T a b) (other : sub T c d)
    (e : T a c z) : T b d z :=
  s _ _ _ (other _ _ (s _ _ _ (up _ _ e)))

-- A set of representatives cannot have two distinct neighbours
-- with the same endpoint key.
theorem unique {V K : Type} (label : V → A) (key : V → K) (adj : V → V → Prop)
    (typed : ∀ x y, adj x y → near T (label x) (label y))
    (reps : ∀ v w, key v = key w → group T (label v) (label w) → v = w)
    (x y z : V) (l : adj x y) (r : adj x z) (e : key y = key z) : y = z :=
  reps y z e (Or.inr ⟨_,typed _ _ l,typed _ _ r⟩)

-- Each productive type has a receiving recipe. A type of minimum
-- rank must have a recipe with no strict dependency.
theorem sink {R : Type} {uses : A → R → Prop} {needs : R → A → Prop}
    (rank : A → Nat) (min : ∀ b, rank a ≤ rank b)
    (recipe : ∃ r, uses a r)
    (down : ∀ r b, uses a r → needs r b → rank b < rank a) :
    ∃ r, uses a r ∧ ∀ b, ¬needs r b := by
  obtain ⟨r,u⟩ := recipe
  exact ⟨r,u,fun b n => Nat.not_lt_of_ge (min b) (down r b u n)⟩

end PairClass
