import PeerSupport

namespace PeerLayers
open RecipeCap PeerSupport

variable {X A : Type}
abbrev Bits (X : Type) := X → Prop
abbrev Count (X A : Type) := Bits X → X → Bag A

def step (F : X → Bag A → Prop) (present : Bits X) (count : Count X A)
    (v : Bits X) (x : X) := present x ∧ F x (count v x)

def read (F : X → Bag A → Prop) (present : Bits X) (count : Count X A)
    (rank : X → Nat) (seed : Bits X) : Nat → Bits X
  | 0 => seed
  | n+1 => fun x => (rank x = 0 ∧ seed x) ∨
                     (0 < rank x ∧ step F present count (read F present count rank seed n) x)

variable {F : X → Bag A → Prop} {pres pre post seed out : Bits X}
    {old count : Count X A} {rank : X → Nat} {L : List A} {n : Nat}

-- Only pivotal coordinates need to respect the rank order.
def lower (F : X → Bag A → Prop) (count : Count X A) (rank : X → Nat) :=
  ∀ x, 0 < rank x → ∀ v w : Bits X,
    (∀ y, rank y < rank x → (v y ↔ w y)) →
    ∀ a, used (F x) a → count v x a = count w x a

theorem layers (all : ∀ a, a ∈ L) (mon : ∀ x, mono (F x))
    (dec : lower F count rank)
    (fixed : ∀ x, post x ↔ step F pres count post x)
    (base : ∀ x, rank x = 0 → (seed x ↔ post x)) :
    ∀ x, rank x ≤ n → (read F pres count rank seed n x ↔ post x) := by
  induction n with
  | zero => exact fun x h => base x (by omega)
  | succ n ih =>
    intro x bound
    by_cases z : rank x = 0
    · simp [read,z,base x z]
    have pos : 0 < rank x := by omega
    have eq := dec x pos (read F pres count rank seed n) post
      (fun y lt => ih y (by omega))
    have h := depends all (mon x) eq
    rw [fixed x]
    simp only [read,z,pos,step,h,false_and,true_and,false_or]

-- Assume exterior presence is unchanged. Counts in the restricted
-- candidate must keep each used coordinate or supply n copies.
theorem restrictBase (all : ∀ a, a ∈ L)
    (mon : ∀ x, mono (F x))
    (cap : ∀ x, rank x = 0 → bounded (F x) n)
    (greatest : ∀ v, (∀ x, v x → step F pres old v x) → ∀ x, v x → pre x)
    (retained : ∀ x, pre x → post x)
    (active : ∀ x, rank x = 0 → out x → post x → pres x ∧ F x (count post x))
    (copy : ∀ x, rank x = 0 → out x → post x → ∀ a, used (F x) a →
      let w := old (fun y => rank y = 0 ∧ out y ∧ post y) x a
      count post x a ≤ w ∨ n ≤ w) :
    ∀ x, rank x = 0 → out x → (pre x ↔ post x) := by
  let v := fun y => rank y = 0 ∧ out y ∧ post y
  have ok : ∀ x, v x → step F pres old v x := by
    rintro x ⟨z,o,p⟩
    obtain ⟨h,g⟩ := active x z o p
    obtain ⟨u,m,l⟩ := basis L all g
    refine ⟨h,mon x u (old v x) m.1 ?_⟩
    intro a
    by_cases k : 0 < u a
    · exact (copy x z o p a ⟨u,m,k⟩).elim (Nat.le_trans (l a))
        (Nat.le_trans (cap x z u m a))
    omega
  exact fun x z o => ⟨retained x,fun p => greatest v ok x ⟨z,o,p⟩⟩

theorem seedCopy {f : X → X}
    (outside : ∀ x, rank x = 0 → out x → (pre x ↔ post x))
    (rep : ∀ x, rank x = 0 → rank (f x) = 0 ∧ out (f x) ∧ (post (f x) ↔ post x)) :
    ∀ x, rank x = 0 → (pre (f x) ↔ post x) := by
  intro x z
  obtain ⟨k,h,e⟩ := rep x z
  exact (outside _ k h).trans e

-- A set left by source removal has an incoming edge at every vertex.
-- Every valid decreasing ranking must assign zero to that entire set.
theorem forcedZero {D : X → X → Prop} {S : X → Prop}
    (incoming : ∀ y, S y → ∃ x, S x ∧ D x y)
    (dec : ∀ x y, D x y → rank y = 0 ∨ rank y < rank x)
    (mx : ∀ x, rank x ≤ n) : ∀ y, S y → rank y = 0 := by
  suffices aux : ∀ k x, S x → rank x ≠ 0 → k ≤ rank x →
      ∀ d, k + d ≤ n from by
    intro y h
    apply Classical.byContradiction
    intro ne
    have := aux 0 y h ne (Nat.zero_le _) (n+1)
    omega
  intro k x h ne lo d
  induction d generalizing k x with
  | zero => have := mx x; omega
  | succ d ih =>
    obtain ⟨z,g,e⟩ := incoming x h
    have lt := (dec z x e).resolve_left ne
    have := ih (k+1) z g (by omega) (by omega)
    omega

end PeerLayers
