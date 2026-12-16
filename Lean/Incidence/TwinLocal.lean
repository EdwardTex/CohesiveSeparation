import CloneCone

namespace TwinLocal
open Cone CloneCone BlockTools
variable {V : Type} {G : V → V → Prop} {x z : V} {k : Nat}

/-- Unrelated triangles in the neighbourhood are allowed. -/
theorem localCore (sym : ∀ i j, G i j → G j i)
    (m : Many k (fun y => G y = G x)) :
    edgeAt G k x z ↔ core G k (G x) z := by
  constructor
  · rintro ⟨D,p,h,t⟩
    exact ⟨D x,fun i e => ⟨h _ _ e,mono (fun _ a => ⟨h _ _ a.2,a.1⟩) (t x i e).2⟩,p⟩
  rintro ⟨S,t,p⟩
  let D := fun i j => (G i = G x ∧ S j) ∨ (S i ∧ G j = G x) ∨ (S i ∧ S j ∧ G i j)
  have star : ∀ i j, G i = G x → S j → G i j := by
    intro i j a b
    rw [a]
    exact (t j b).1
  have sub : ∀ i j, D i j → G i j := by
    rintro i j (⟨a,b⟩|⟨a,b⟩|⟨_,_,e⟩)
    · exact star i j a b
    · exact sym _ _ (star j i b a)
    exact e
  refine ⟨D,.inl ⟨rfl,p⟩,sub,fun i j h => ⟨h,?_⟩⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b,_⟩
  · exact mono (fun _ r => ⟨.inl ⟨a,r.2⟩,.inr (.inr ⟨b,r.2,r.1⟩)⟩) (t _ b).2
  · exact mono (fun _ r => ⟨.inr (.inr ⟨a,r.2,r.1⟩),.inl ⟨b,r.2⟩⟩) (t _ a).2
  exact mono (fun _ r => ⟨.inr (.inl ⟨a,r⟩),.inr (.inl ⟨b,r⟩)⟩) m

end TwinLocal
