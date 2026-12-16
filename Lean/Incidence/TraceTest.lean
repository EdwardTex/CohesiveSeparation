import TraceCount
namespace TraceTest
open TraceUnion TraceCell TraceCount
variable {I V : Type} {B : Host V} {G : I → Host V} {E S : I → Edge V}
  {d : I → Nat} {Z : Edge V}

-- G i is the private positive test. A bridge is a positive test using
-- both i and j. Deleting either yields a quiet combined host.
def bridge (B : Host V) (G : I → Host V) (E : I → Edge V) (i j : I) :=
  ∃ H D F : Host V, ∃ l T, gains B H l T ∧
    quiet B D ∧ loss (G i) D (E i) ∧ loss H D (E i) ∧
    quiet B F ∧ loss (G j) F (E j) ∧ loss H F (E j) ∧
    ∀ z, E j z → ¬E i z → ∀ x, E i x →
      ∃ a, D a ∧ a x ∧ a z ∧ ∀ w, a w → E i w ∨ w = z

theorem pair (p : ∀ i, gains B (G i) (d i) (S i)) {i j : I}
    (link : bridge B G E i j) : d i = d j ∧ sub (E j) (S i) := by
  obtain ⟨H,D,F,l,T,u,n,a,b,m,c,e,t⟩ := link
  refine ⟨(align (p i) u n a b).trans (align (p j) u m c e).symm,?_⟩
  intro z r
  by_cases h : E i z
  · exact must (p i) n a z h
  · exact force (p i) u n a b (must u m e z r) (t z r h)

-- Negative test for a nonempty J. The last record comes from a private
-- context and is needed only to pay a root in the full pattern.
def negative (B : Host V) (G : I → Host V) (E S : I → Edge V)
    (Z : Edge V) (J : I → Prop) :=
  ∃ D, quiet B D ∧ (∀ i, J i → loss (G i) D (E i)) ∧
    (∀ j, ¬J j → D (E j) ∧ ∀ i, J i → ¬G i (E j)) ∧
    ∀ i, J i → ∃ a, D a ∧ sub a (S i) ∧ sub Z a ∧ ∀ j, J j → j ≠ i → ¬G j a

theorem recover (p : ∀ i, gains B (G i) (d i) (S i))
    (links : ∀ i j, i ≠ j → bridge B G E i j)
    (own : ∀ i, sub (E i) (S i)) (root : ∀ i, sub Z (E i))
    {i j : I} (ne : j ≠ i) {J : I → Prop} (h : J i) (neg : negative B G E S Z J) :
    ∃ v, ¬Z v ∧ ∀ a, E a v ↔ J a := by
  obtain ⟨D,n,l,o,b⟩ := neg
  have same (a : I) (_ : J a) : gains B (G a) (d i) (S a) := by
    by_cases eq : i = a
    · rw [eq]; exact p a
    · rw [(pair p (links i a eq)).1]; exact p a
  have cover (a : I) (_ : J a) (w : I) : sub (E w) (S a) := by
    by_cases eq : w = a
    · rw [eq]; exact own a
    · exact (pair p (links a w (Ne.symm eq))).2
  apply pattern same n ⟨i,h⟩ l cover o
  intro v z _
  by_cases t : J j
  · exact common b h t ne v z
  · exact ⟨i,h,E j,⟨(o j t).1,root j v z,fun w e => ⟨i,h,cover i h j w e⟩⟩,(o j t).2 i h⟩

theorem capacity {n : Nat} {G : Fin (n+2) → Host V} {E S : Fin (n+2) → Edge V}
    {d : Fin (n+2) → Nat} (p : ∀ i, gains B (G i) (d i) (S i))
    (links : ∀ i j, i ≠ j → bridge B G E i j)
    (own : ∀ i, sub (E i) (S i)) (root : ∀ i, sub Z (E i))
    (neg : ∀ J, J 0 → negative B G E S Z J)
    (xs : List V) (free : ∀ v, E 0 v ∧ ¬Z v → v ∈ xs) : 2^(n+1) ≤ xs.length := by
  apply BlockTools.bound _ free
  apply count
  intro J h
  exact recover p links own root (j := ⟨1,by omega⟩) (fun e => Nat.one_ne_zero (congrArg Fin.val e)) h (neg J h)

end TraceTest
