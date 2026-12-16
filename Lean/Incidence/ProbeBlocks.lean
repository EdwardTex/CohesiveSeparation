import Std

namespace ProbeBlocks

variable {X : Type} (anc : X → X → Prop)

-- Within a component the public entry is the first marked endpoint, with
-- remaining visits delegated to a smaller structure.
def answer (first : Option X) (rest : X → Prop) (v : X) :=
  (∃ a, first = some a ∧ anc v a) ∨ rest v

theorem fresh (x v : X) :
    answer anc (some x) (fun _ => False) v ↔ anc v x := by
  simp [answer]

theorem delegate (first x v : X) (rest : X → Prop) :
    answer anc (some first) (fun y => rest y ∨ anc y x) v ↔
    answer anc (some first) rest v ∨ anc v x := by
  simp [answer, or_assoc]

-- A successful stop at a nonempty component. All queries strictly above
-- it have the same answer along either root path.
theorem stop (prior : X → Prop) (stored : X → Prop)
    (valid : ∀ v, stored v ↔ ∃ a, prior a ∧ anc v a)
    (u x v : X) (first : prior u) (same : anc v x → anc v u) :
    stored v ↔ ∃ a, (prior a ∨ a = x) ∧ anc v a := by
  rw [valid]
  constructor
  · rintro ⟨a,p,h⟩
    exact ⟨a,.inl p,h⟩
  rintro ⟨a,p|rfl,h⟩
  · exact ⟨a,p,h⟩
  · exact ⟨u,first,same h⟩

theorem chain (trans : ∀ a b c, anc a b → anc b c → anc a c)
    (a b : X) (line : anc a b ∨ anc b a) :
    ∃ c, (c = a ∨ c = b) ∧ ∀ v, anc v c ↔ anc v a ∨ anc v b := by
  rcases line with p|p
  · refine ⟨b,.inr rfl,fun v => ⟨Or.inr,?_⟩⟩
    exact fun o => o.elim (fun h => trans v a b h p) id
  · refine ⟨a,.inl rfl,fun v => ⟨Or.inl,?_⟩⟩
    exact fun o => o.elim id (fun h => trans v b a h p)

-- One path through the recursive decomposition. A layer scans up to k
-- component entries from bottom to top, recursing at most once.
inductive Scan (k : Nat) : Nat → Nat → Prop
  | base {m : Nat} : m ≤ k → Scan k 1 m
  | finish {m q : Nat} : m ≤ k → Scan k (q+1) m
  | overflow {m q n : Nat} : m ≤ k → Scan k q n → Scan k (q+1) (m+n)

theorem cost {k q n : Nat} (s : Scan k q n) : n ≤ q*k := by
  induction s with
  | base h => simpa using h
  | finish h => rw [Nat.succ_mul]; omega
  | overflow h _ ih => rw [Nat.succ_mul]; omega

end ProbeBlocks
