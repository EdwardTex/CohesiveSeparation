import DemandCycle

namespace MixedCover
open DemandCycle DeltaFamily Cone
variable {V I Z : Type} (G : System V I) (move : I → Z → Z)

/- Each port sends a fixed sheet to a unique other sheet. Pointwise
   counts survive projection because a fixed port cannot count the
   same original neighbour on two different sheets. -/
def lift : System (V × Z) I :=
  ⟨fun x i y => G.edge x.1 i y.1 ∧ y.2 = move i x.2, fun x => G.need x.1⟩

def image (S : V × Z → Prop) (x : V) := ∃ z, S (x,z)

theorem push {S : V × Z → Prop} (h : sub S (step (lift G move) S)) :
    sub (image S) (step G (image S)) := by
  rintro x ⟨z,l⟩ i
  apply mapMany (fun w y => w = (y,move i z)) _ _ (h _ l i)
  · rintro ⟨u,v⟩ ⟨⟨p,e⟩,q⟩
    exact ⟨u,⟨p,v,q⟩,Prod.ext rfl e⟩
  · intro u v w a b
    exact a.trans b.symm

theorem pull {S : V → Prop} (h : sub S (step G S)) :
    sub (fun x => S x.1) (step (lift G move) (fun x => S x.1)) := by
  intro x p i
  obtain ⟨f,t,d⟩ := h _ p i
  exact ⟨fun j => (f j,move i x.2),fun j => ⟨⟨(t j).1,rfl⟩,(t j).2⟩,
    fun _ _ e => d _ _ (congrArg Prod.fst e)⟩

theorem exactBit (x : V) (z : Z) :
    live (lift G move) (x,z) ↔ live G x := by
  constructor
  · intro a
    exact ⟨_,push G move greatest,z,a⟩
  · intro a
    exact ⟨_,pull G move greatest,a⟩

theorem delta (H : System V I) (z : Z) :
    (∃ p, live (lift H move) p ∧ ¬live (lift G move) p) ↔
      ∃ x, live H x ∧ ¬live G x := by
  constructor
  · rintro ⟨⟨x,u⟩,p,q⟩
    exact ⟨x,(exactBit H move x u).mp p,fun a => q ((exactBit G move x u).mpr a)⟩
  · rintro ⟨x,p,q⟩
    exact ⟨(x,z),(exactBit H move x z).mpr p,fun a => q ((exactBit G move x z).mp a)⟩

-- Partial is the snapshot immediately after this matching edge.
-- The marked copy and all peer copies already have their final stars.
theorem peers (H : System (V × Z) I) (x : V) (z : Z) {n : Nat}
    (finish : ∀ i w, H.edge (x,z) i w ↔ (lift G move).edge (x,z) i w)
    (rest : ∀ r, r ≠ x → (∀ i v, G.edge x i v ↔ G.edge r i v) → ∀ i w, H.edge (r,z) i w ↔ (lift G move).edge (r,z) i w)
    (h : Many n (fun r => r ≠ x ∧ ∀ i v, G.edge x i v ↔ G.edge r i v)) :
    Many n (fun u => u ≠ (x,z) ∧ ∀ i w, H.edge (x,z) i w ↔ H.edge u i w) := by
  obtain ⟨f,t,d⟩ := h
  refine ⟨fun j => (f j,z),?_,fun _ _ e => d _ _ (congrArg Prod.fst e)⟩
  intro j
  refine ⟨fun e => (t j).1 (congrArg Prod.fst e),?_⟩
  intro i w
  rw [finish,rest _ (t j).1 (t j).2]
  exact and_congr ((t j).2 i w.1) Iff.rfl

-- A stale initial table may be passed to every global subtest.
-- If it is ever wrong, a previous subtest has already answered yes.
theorem firstHit (P : Nat → V → Prop) (report : Nat → Prop)
    (inc : ∀ j x, P j x → P (j+1) x)
    (test : ∀ j, P j = P 0 → (report j ↔ ∃ x, P (j+1) x ∧ ¬P j x))
    (n : Nat) :
    (∃ j, j < n ∧ report j) ↔ ∃ x, P n x ∧ ¬P 0 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases rise : ∃ x, P n x ∧ ¬P 0 x
    · obtain ⟨j,l,m⟩ := ih.mpr rise
      obtain ⟨x,h,q⟩ := rise
      exact iff_of_true ⟨j,by omega,m⟩ ⟨x,inc n x h,q⟩
    have eq : P n = P 0 := by
      funext x
      apply propext
      have up : ∀ k, P 0 x → P k x := by
        intro k
        induction k with
        | zero => exact id
        | succ k h => exact fun a => inc k x (h a)
      exact ⟨fun p => Classical.byContradiction (fun q => rise ⟨x,p,q⟩),up n⟩
    have h := test n eq
    rw [eq] at h
    constructor
    · rintro ⟨j,l,m⟩
      by_cases a : j = n
      · exact h.mp (a ▸ m)
      exact (rise (ih.mp ⟨j,by omega,m⟩)).elim
    · exact fun a => ⟨n,by omega,h.mpr a⟩

end MixedCover
