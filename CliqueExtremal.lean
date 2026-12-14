import Std
namespace CliqueExtremal

-- A and B are complements after and before an insertion batch.
-- a, b count maximal independent sets, c counts common sets.
structure Counts where
  a : Nat
  b : Nat
  c : Nat

def join (x y : Counts) : Counts := ⟨x.a*y.a,x.b*y.b,x.c*y.c⟩

def product : List Counts → Counts
  | [] => ⟨1,1,1⟩
  | x::xs => join x (product xs)

def Safe (p q : Nat) (x : Counts) : Prop :=
  x.b ≤ x.a ∧ (q*x.b ≤ p*x.a ∨ x.c = x.b)

theorem scale {p q a b u v : Nat} (h : q*b ≤ p*a) (k : v ≤ u) :
    q*(b*v) ≤ p*(a*u) := by
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul h k

theorem closed {p q : Nat} {x y : Counts} (h : Safe p q x) (k : Safe p q y) :
    Safe p q (join x y) := by
  refine ⟨Nat.mul_le_mul h.1 k.1,?_⟩
  simp only [join]
  rcases h.2 with a|a
  · exact Or.inl (scale a k.1)
  rcases k.2 with b|b
  · left
    rw [Nat.mul_comm x.b,Nat.mul_comm x.a]
    exact scale b h.1
  · right; rw [a,b]

theorem combine {p q : Nat} (xs : List Counts) (h : ∀ x ∈ xs, Safe p q x) :
    Safe p q (product xs) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,.inr rfl⟩
  | cons x xs ih =>
    exact closed (h x (by simp)) (ih fun y m => h y (List.mem_cons_of_mem _ m))

-- Numeric consequences of the connected graph bounds of Griggs et al.
theorem large_triangles (r : Nat) :
    9*(2*3^(r+3)+2^(r+3)) < 7*3^(r+4) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r+1+3 = r+3+1 by omega,show r+1+4 = r+4+1 by omega,
        Nat.pow_succ 3 (r+3),Nat.pow_succ 2 (r+3),Nat.pow_succ 3 (r+4)]
    omega

theorem large_pair (r : Nat) :
    6*(4*3^(r+1)+3*2^r) ≤ 5*(2*3^(r+2)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ 3 (r+1),Nat.pow_succ 2 r,
        Nat.pow_succ 3 (r+2)]
    omega

-- Inputs for a connected B-component tiled by triangles of A.
inductive Tri : Counts → Prop
  | intact : Tri ⟨3,3,3⟩
  | six (b c : Nat) (bound : b ≤ 8) (eq : b = 8 → c = b) : Tri ⟨9,b,c⟩
  | nine (b c : Nat) (bound : b ≤ 22) (eq : b = 22 → c = b) : Tri ⟨27,b,c⟩
  | big (r b c : Nat) (bound : b ≤ 2*3^(r+3)+2^(r+3)) : Tri ⟨3^(r+4),b,c⟩

inductive Mixed : Counts → Prop
  | tri {x} : Tri x → Mixed x
  | intact : Mixed ⟨2,2,2⟩
  | five (b c : Nat) (bound : b ≤ 5) : Mixed ⟨6,b,c⟩
  | big (r b c : Nat) (bound : b ≤ 4*3^(r+1)+3*2^r) : Mixed ⟨2*3^(r+2),b,c⟩

theorem triSafe {x : Counts} (h : Tri x) : Safe 7 9 x := by
  cases h with
  | intact => exact ⟨Nat.le_refl _,.inr rfl⟩
  | six b c bound eq => simp only [Safe]; omega
  | nine b c bound eq => simp only [Safe]; omega
  | big r b c bound => have := large_triangles r; simp only [Safe]; omega

theorem mixedSafe {x : Counts} (h : Mixed x) : Safe 5 6 x := by
  cases h with
  | tri h =>
    obtain ⟨a,b⟩ := triSafe h
    unfold Safe; omega
  | intact => exact ⟨Nat.le_refl _,.inr rfl⟩
  | five b c bound => simp only [Safe]; omega
  | big r b c bound => have := large_pair r; simp only [Safe]; omega

-- The three cases are furnished by Moon–Moser, Jin–Li and the
-- component decomposition in the manuscript. They are inputs, not axioms.
inductive Cases (K : Counts → Prop) (g : Nat) (x : Counts) : Prop
  | neither (a : 9*x.a ≤ 8*g) (b : 9*x.b ≤ 8*g)
  | before (a : 3*x.a ≤ 2*g) (b : x.b = g)
  | after (a : x.a = g) (xs : List Counts) (e : x = product xs)
          (localBound : ∀ y ∈ xs, K y)

def change (x : Counts) := x.a + x.b - 2*x.c

theorem residue_zero {g : Nat} {x : Counts} (h : Cases Tri g x) :
    9 * change x ≤ 16 * g := by
  unfold change
  cases h with
  | neither a b => omega
  | before a b => omega
  | after a xs e localBound =>
    have k := combine xs (fun y m => triSafe (localBound y m))
    rw [← e] at k
    unfold Safe at k; omega

theorem residue_two {g : Nat} {x : Counts} (h : Cases Mixed g x) :
    6 * change x ≤ 11 * g := by
  unfold change
  cases h with
  | neither a b => omega
  | before a b => omega
  | after a xs e localBound =>
    have k := combine xs (fun y m => mixedSafe (localBound y m))
    rw [← e] at k
    unfold Safe at k; omega

theorem residue_one (x : Counts) (g : Nat) (a : x.a ≤ g) (b : x.b ≤ g) :
    change x ≤ 2*g := by unfold change; omega

theorem witnesses (t : Nat) :
    change (join ⟨8,8,0⟩ ⟨t,t,t⟩) = 16*t ∧
    change (join ⟨4,4,0⟩ ⟨t,t,t⟩) = 8*t ∧
    change (join ⟨6,5,0⟩ ⟨t,t,t⟩) = 11*t := by
  simp [join,change]; omega

#print axioms residue_zero
#print axioms residue_two
end CliqueExtremal
