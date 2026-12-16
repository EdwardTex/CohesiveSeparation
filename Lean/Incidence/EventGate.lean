import TwinProduct

namespace EventGate
open Cone Online TwinProduct

-- The two spokes toward h and d have different roles. One
-- contributes a multiplicity, the other contributes one key.
theorem terminalQ {k q w s : Nat} (h : q < k) (a : w ≤ q) (b : s ≤ 1) :
    k ≤ k-q-1 + w + s ↔ w = q ∧ s = 1 := by omega

theorem cellQ {k q l r p : Nat} (h : 2*q < k) (a : l ≤ q) (b : r ≤ q)
    (c : p ≤ k-2*q) : k ≤ l + r + p ↔ l = q ∧ r = q ∧ p = k-2*q := by omega

theorem terminal {k w s : Nat} (h : 3 ≤ k) (a : w ≤ 2) (b : s ≤ 1) :
    k ≤ k-3 + w + s ↔ w = 2 ∧ s = 1 := by omega

theorem leaf {w l a : Nat} (z : w ≤ 2) (u : l ≤ 1) (v : a ≤ 1) :
    (2 ≤ l+a ∧ (l = 1 → 2 ≤ w)) ↔ w = 2 ∧ l = 1 ∧ a = 1 := by omega

theorem ring {k n s : Nat} (h : 1 ≤ k) (a : n ≤ k-1) (b : s ≤ 1) :
    k ≤ n + s ↔ n = k-1 ∧ s = 1 := by omega

theorem cell {k l r p : Nat} (h : 5 ≤ k) (a : l ≤ 2) (b : r ≤ 2)
    (c : p ≤ k-4) : k ≤ l + r + p ↔ l = 2 ∧ r = 2 ∧ p = k-4 := by omega

variable {k d : Nat} {m : Prop} {l r : Fin k → Prop}
  {M : Matrix d} {u v : Vec d}

-- One private hub. An arm gets a single contribution per opposite vertex.
structure Check (k : Nat) (m : Prop) (l r : Fin k → Prop) where
  P : Fin k → Fin k → Prop
  A : Fin k → Prop
  B : Fin k → Prop
  tight : ∀ i j, P i j → m ∧ l i ∧ r j ∧ A i ∧ B j
  row : ∀ i, A i → Many k (P i)
  col : ∀ j, B j → Many k (fun i => P i j)

theorem force (s : Check k m l r) {a b} (p : s.P a b) :
    m ∧ (∀ i, l i) ∧ (∀ j, r j) := by
  obtain ⟨e,_,_,x,y⟩ := s.tight _ _ p
  exact ⟨e,fun i => (s.tight _ _ (CloneCone.allUsed (s.col b y) i)).2.1,
    fun j => (s.tight _ _ (CloneCone.allUsed (s.row a x) j)).2.2.1⟩

theorem product (big : 5 ≤ k) :
    (∃ i j, ∃ s : Check k (M i j) (ready u i) (ready v j),
      ∃ a b, s.P a b) ↔ yes M u v := by
  let o : Fin k := ⟨0,by omega⟩
  constructor
  · rintro ⟨i,j,s,a,b,p⟩
    obtain ⟨e,x,y⟩ := force s p
    exact ⟨i,j,(x o).resolve_left (fun h => h rfl),e,(y o).resolve_left (fun h => h rfl)⟩
  rintro ⟨i,j,x,e,y⟩
  have all : Many k (fun _ : Fin k => True) := ⟨id,fun _ => trivial,fun _ _ h => h⟩
  exact ⟨i,j,⟨fun _ _ => True,fun _ => True,fun _ => True,
    fun _ _ _ => ⟨e,.inr x,.inr y,trivial,trivial⟩,fun _ _ => all,
    fun _ _ => all⟩,o,o,trivial⟩

-- Any live unprotected base forces every copy, even before the edit.
variable {V : Type} {H : V → V → Prop} {P : Fin k → V → Prop} {F : V → V → Prop}

theorem bases (rule : ∀ a b, F a b → H a b ∧ Many k (fun i => P i a ∧ P i b))
    (needs : ∀ i a, P i a → ∃ b, F a b) :
    ∀ i j a, P i a → P j a := by
  intro i j a x
  obtain ⟨b,f⟩ := needs i a x
  exact (CloneCone.allUsed (rule _ _ f).2 j).1

theorem lift (S : V → Prop) (a b : V) (x : S a) (y : S b) :
    Many k (fun _ : Fin k => S a ∧ S b) :=
  ⟨id,fun _ => ⟨x,y⟩,fun _ _ h => h⟩

end EventGate
