import Transfer
namespace Cohesive

variable {V : Type}
def directed (A : Link V) (i : C) (x : V) (j : C) (y : V) :=
  A i x j y && arc i j

def witnessC (A : Link V) (i : C) (x : V) (j : C) (y : V) (l : C) (z : V) :=
  directed A j y l z && directed A l z i x

def witnessF (A : Link V) (i : C) (x : V) (j : C) (y : V) (l : C) (z : V) :=
  (directed A l z i x && directed A l z j y) ||
  (directed A i x l z && directed A l z j y) ||
  (directed A i x l z && directed A j y l z)

theorem oriented (A : Link V) (i : C) (x : V) (j : C) (y : V)
    (d : directed A i x j y = true) : directed A j y i x = false := by
  simp [directed,(template i j (Bool.and_eq_true_iff.mp d).2).1]

theorem gate (L : List V) (p : V → Bool) (b : Bool) :
    L.countP (fun z => p z && b) = if b then L.countP p else 0 := by
  cases b <;> simp

def raw (S : Layers V) (w : C → V → Bool) :=
  total (fun l => (S l).countP (w l))

theorem supportIdentity (S : Layers V) (A : Link V)
    (sym : ∀ i x j y, A i x j y = A j y i x) (i : C) (x : V) (j : C) (y : V) :
    raw S (witnessC A i x j y) = total (masked (cyc i j) (common S A i x j y)) ∧
    raw S (witnessF A i x j y) = total (masked (flow i j) (common S A i x j y)) := by
  constructor
  · apply congrArg total
    funext l
    unfold masked common
    rw [← gate]
    apply List.countP_congr
    intro z _
    simp only [witnessC,directed,cyc,sym l z i x,Bool.and_eq_true]
    simp [and_assoc,and_left_comm,and_comm]
  · apply congrArg total
    funext l
    unfold masked common
    rw [← gate]
    apply List.countP_congr
    intro z _
    simp only [witnessF,directed,flow,sym l z i x,sym l z j y]
    cases A i x l z <;> cases A j y l z <;> simp

-- The two budget problems expressed using the direct arc predicates.
def RawValid (S : Layers V) (A : Link V) (k b : Nat) :=
  (∀ i, (S i).Nodup) ∧ (∀ i x j y, A i x j y = A j y i x) ∧
  (∀ i x y, A i x i y = false) ∧ total (size S) ≤ b ∧
  (∃ i x j y, Edge S A i x j y) ∧
  (∀ i x, x ∈ S i → ∃ j y, Edge S A i x j y) ∧
  ∀ i x j y, x ∈ S i → y ∈ S j → directed A i x j y = true →
    2*k ≤ raw S (witnessC A i x j y) ∧ 3*k ≤ raw S (witnessF A i x j y)

theorem bridge (S : Layers V) (A : Link V) (k b : Nat) :
    Valid S A k b ↔ RawValid S A k b := by
  constructor
  · intro h
    refine ⟨h.distinct,h.sym,h.independent,h.limit,h.nonempty,h.active,?_⟩
    intro i x j y hx hy a
    obtain ⟨e,d⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨u,v⟩ := supportIdentity S A h.sym i x j y
    rw [u,v]; exact h.support i x j y ⟨hx,hy,e⟩ d
  · rintro ⟨nd,sym,ind,lim,ne,act,f⟩
    refine ⟨nd,sym,ind,lim,ne,act,?_⟩
    intro i x j y e d
    obtain ⟨u,v⟩ := supportIdentity S A sym i x j y
    rw [← u,← v]
    exact f i x j y e.1 e.2.1 (Bool.and_eq_true_iff.mpr ⟨e.2.2,d⟩)

theorem biclique_to_dtruss (B : V → V → Bool) {k : Nat} (hk : 0 < k) :
    Balanced B k ↔ ∃ S, RawValid S (host B) k (7*k) := by
  simp only [← bridge]
  exact reduction B hk

theorem bicore_to_dtruss (B : V → V → Bool) {k : Nat} (hk : 0 < k) (b : Nat) :
    SmallCore B k b ↔ ∃ S, Caps S k ∧ RawValid S (host B) k (b+5*k) := by
  simp only [← bridge]
  exact transfer B hk b

#print axioms biclique_to_dtruss
#print axioms bicore_to_dtruss
end Cohesive
