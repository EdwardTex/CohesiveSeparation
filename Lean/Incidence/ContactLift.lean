import ContactGeometry

namespace ContactLift
open HyperTriangle DeltaFamily UniformSeal ContactGeometry
variable {V W E : Type} {S T U : SetOf V}

-- Replace each point by a nonempty fibre. The projection need
-- not be injective. Each edge may also use private labels.
def expand (π : W → V) (P : E → SetOf V) (tags : E → SetOf E)
    (i : E) : SetOf (Sum W E)
  | .inl w => P i (π w)
  | .inr k => tags i k

variable {π : W → V} {P : E → SetOf V} {tags : E → SetOf E}

theorem project (sur : ∀ v, ∃ w, π w = v)
    (priv : ∀ i j k, tags i k → tags j k → i = j)
    (i j k : E) :
    tri (expand π P tags i) (expand π P tags j) (expand π P tags k) ↔
    tri (P i) (P j) (P k) := by
  have down : ∀ a b, expand π P tags a ≠ expand π P tags b →
      meet (expand π P tags a) (expand π P tags b) → meet (P a) (P b) := by
    rintro a b ne ⟨w|t,l,r⟩
    · exact ⟨π w,l,r⟩
    exact (ne (congrArg _ (priv _ _ t l r))).elim
  have up : ∀ a b, meet (P a) (P b) → meet (expand π P tags a) (expand π P tags b) := by
    rintro a b ⟨v,l,r⟩
    obtain ⟨w,rfl⟩ := sur v
    exact ⟨.inl w,l,r⟩
  constructor
  · intro t
    obtain ⟨a,b,c⟩ := distinct t
    refine ⟨down _ _ a t.1,down _ _ b t.2.1,down _ _ c t.2.2.1,?_⟩
    rintro ⟨v,f,g,h⟩
    obtain ⟨w,rfl⟩ := sur v
    exact t.2.2.2 ⟨.inl w,f,g,h⟩
  intro t
  refine ⟨up _ _ t.1,up _ _ t.2.1,up _ _ t.2.2.1,?_⟩
  rintro ⟨w|z,l,r,h⟩
  · exact t.2.2.2 ⟨π w,l,r,h⟩
  exact (distinct t).1 (congrArg _ (priv _ _ z l r))

-- An external record meeting the base once cannot join two
-- other records from two different components in a triangle.
theorem across {D A B C : SetOf V} {x : V}
    (one : arm D A x) (ab : ∀ i, A i → B i → D i)
    (ac : ∀ i, A i → C i → D i) : ¬tri A B C := by
  rintro ⟨⟨i,u,v⟩,⟨j,s,t⟩,_,bad⟩
  exact bad ⟨x,one.1,one.2 i (ab i u v) u ▸ v,one.2 j (ac j s t) s ▸ t⟩

-- All three projected records can use the same vertex group.
-- At most one omitted vertex in each shadow leaves at most one
-- point in each pairwise contact when no point belongs to all three.
theorem shadow (Covers : SetOf V) (live : meet S T)
    (only : ∀ i, S i → T i → Covers i)
    (miss : ∀ i j, Covers i → Covers j → ¬U i → ¬U j → i = j)
    (empty : ¬shared S T U) : single S T := by
  obtain ⟨x,a,b⟩ := live
  exact ⟨x,a,b,fun y u v => miss _ _ (only _ u v) (only _ a b)
    (fun h => empty ⟨_,u,v,h⟩) (fun h => empty ⟨_,a,b,h⟩)⟩

end ContactLift
