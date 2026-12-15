import Std
namespace Butterfly

/- Local statement for the graph after adjoining one universal vertex
   per shore.  The combinatorial counting identity is supplied by the caller.
   L and R range over selected original vertices only. -/
variable {L R : Type}

structure Instance (L R : Type) where
  edge : L → R → Prop
  dl : L → Nat
  dr : R → Nat
  leftApex : Bool
  rightApex : Bool
  butterfly : L → R → Nat
  hasEdge : ∃ x y, edge x y
  activeL : ∀ x, ∃ y, edge x y
  activeR : ∀ y, ∃ x, edge x y
  lcap : ∀ x, dl x ≤ 4
  rcap : ∀ y, dr y ≤ 3
  port : ∀ y, 2 ≤ dr y → ∃ x, edge x y ∧ dl x ≤ 3
  count : ∀ x y, edge x y → butterfly x y =
    (if leftApex then dl x - 1 else 0) +
    (if rightApex then dr y - 1 else 0) +
    (if leftApex && rightApex then 1 else 0)

theorem originalEdges (G : Instance L R) :
    (∀ x y, G.edge x y → 5 ≤ G.butterfly x y) ↔
    G.leftApex = true ∧ G.rightApex = true ∧
    (∀ x, 3 ≤ G.dl x) ∧ (∀ y, 3 ≤ G.dr y) := by
  constructor
  · intro h
    have both : G.leftApex = true ∧ G.rightApex = true := by
      obtain ⟨x,y,e⟩ := G.hasEdge
      have H := h x y e
      rw [G.count x y e] at H
      have := G.lcap x
      have := G.rcap y
      cases a : G.leftApex <;> cases b : G.rightApex <;>
        simp [a,b] at H ⊢ <;> omega
    have sum (x y) (e : G.edge x y) : 6 ≤ G.dl x + G.dr y := by
      have H := h x y e
      rw [G.count x y e] at H
      simp [both.1,both.2] at H
      have := G.lcap x
      have := G.rcap y
      omega
    refine ⟨both.1,both.2,?_,?_⟩
    · intro x
      obtain ⟨y,e⟩ := G.activeL x
      have := sum x y e
      have := G.rcap y
      omega
    · intro y
      obtain ⟨x,e⟩ := G.activeR y
      have := sum x y e
      have := G.lcap x
      obtain ⟨u,f,hu⟩ := G.port y (by omega)
      have := sum u y f
      omega
  · rintro ⟨a,b,l,r⟩ x y e
    simp [G.count x y e,a,b]
    have := l x
    have := r y
    omega

-- Objective bounds for a cubic vertex-cover instance of order n.
-- a is the number of additional vertices after the bi-core reduction.
theorem lReduction (n opt cover a : Nat) (n4 : 4 ≤ n)
    (lb : n ≤ 2*opt) (ub : opt ≤ cover) (ha : a ≤ 15) :
    49*n/2 + 10*opt + a ≤ 67*opt ∧
    (49*n/2 + 10*cover + a) - (49*n/2 + 10*opt + a) = 10*(cover - opt) := by
  omega
#print axioms originalEdges
#print axioms lReduction
end Butterfly
