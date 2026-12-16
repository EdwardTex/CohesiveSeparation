import TraceUnion
namespace TraceCell
open Cone TraceUnion
variable {V I : Type} {B D : Host V} {G : I → Host V} {k : Nat}
  {S E : I → Edge V} {J : I → Prop} {root : Edge V}

def together (J : I → Prop) (S : I → Edge V) (v : V) := ∃ i, J i ∧ S i v

-- A quiet union with one lost record per witness has a deficient vertex.
theorem deficit (p : ∀ i, J i → gains B (G i) k (S i)) (n : quiet B D)
    (some : ∃ i, J i) :
    ∃ v, together J S v ∧ ¬Many k (inc D (together J S) v) := by
  obtain ⟨i,a⟩ := some
  apply Classical.byContradiction
  intro no
  apply exclude n (p i a) (U := together J S) (fun _ h => ⟨i,a,h⟩)
  intro v m
  exact Classical.byContradiction (fun t => no ⟨v,m,t⟩)

theorem pattern (p : ∀ i, J i → gains B (G i) k (S i)) (n : quiet B D)
    (some : ∃ i, J i) (d : ∀ i, J i → loss (G i) D (E i))
    (cover : ∀ i, J i → ∀ j, sub (E j) (S i))
    (other : ∀ j, ¬J j → D (E j) ∧ ∀ i, J i → ¬G i (E j))
    (payRoot : ∀ v, root v → (∀ i, J i → E i v) →
      ∃ i, J i ∧ ∃ a, inc D (together J S) v a ∧ ¬G i a) :
    ∃ v, ¬root v ∧ ∀ i, E i v ↔ J i := by
  obtain ⟨v,m,no⟩ := deficit p n some
  have inside (i : I) (h : J i) : S i v := by
    obtain ⟨j,b,t⟩ := m
    by_cases e : E j v
    · exact cover i h j _ e
    · exact (no (avoid (p j b).1 (fun _ g => ⟨j,b,g⟩) (d j b) t e)).elim
  have all (i : I) (h : J i) : E i v :=
    Classical.byContradiction fun e => no (avoid (p i h).1 (fun _ g => ⟨i,h,g⟩) (d i h)
      (inside i h) e)
  have old (i : I) (h : J i) (a : Edge V) (t : inc D (together J S) v a) : G i a :=
    Classical.byContradiction fun bad => no (TraceUnion.replace (p i h).1 (fun _ g => ⟨i,h,g⟩)
      (d i h) (inside i h) t (fun r => bad r.1))
  refine ⟨v,?_,fun i => ⟨?_,all i⟩⟩
  · intro r
    obtain ⟨i,h,a,t,b⟩ := payRoot _ r all
    exact b (old i h a t)
  · intro t
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,h⟩ := some
    exact (other i bad).2 j h (old j h (E i)
      ⟨(other i bad).1,t,fun w x => ⟨j,h,cover j h i w x⟩⟩)

-- For the full cell the paying record can be from any other private context.
theorem common
    (h : ∀ i, J i → ∃ a, D a ∧ sub a (S i) ∧ (∀ v, root v → a v) ∧
        ∀ j, J j → j ≠ i → ¬G j a)
    {i j : I} (u : J i) (w : J j) (ne : j ≠ i) (v : V) (m : root v) :
    ∃ l, J l ∧ ∃ a, inc D (together J S) v a ∧ ¬G l a := by
  obtain ⟨a,d,s,r,b⟩ := h i u
  exact ⟨j,w,a,⟨d,r v m,fun _ t => ⟨i,u,s _ t⟩⟩,b j w ne⟩

end TraceCell
