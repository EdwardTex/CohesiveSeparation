import CubeFormula

namespace CubeDepth

-- Padded binary decision trees can use a dummy split after an early leaf.
inductive Leaves : Nat → Nat → Prop
  | done (b : Bool) : Leaves 0 b.toNat
  | split {k l r} : Leaves k l → Leaves k r → Leaves (k+1) (l+r)

theorem boundedLeaves {k t : Nat} (h : Leaves k t) : t ≤ 2^k := by
  induction h with
  | done b => cases b <;> decide
  | @split k l r _ _ a b =>
    rw [Nat.pow_succ]
    omega

-- Uniform positive counts at k+1 bits must be even for depth at most k.
theorem evenTest {m s : Nat} (count : s = 2*m) : s % 2 = 0 := by omega

theorem dropLast (x t b : Nat) (bit : b ≤ 1) :
    2*t ≤ 2*x + b ↔ t ≤ x := by omega

variable {X : Type}

def below (g f : X → Bool) := ∀ x, g x = true → f x = true
def gap (g f : X → Bool) := ∃ x, f x = true ∧ g x = false

theorem different {g f : X → Bool} (h : below g f) (n : g ≠ f) : gap g f := by
  apply Classical.byContradiction
  intro no
  apply n
  funext x
  cases a : g x <;> cases b : f x
  · rfl
  · exact False.elim (no ⟨x,b,a⟩)
  · exact (Bool.false_ne_true (b.symm.trans (h x a))).elim
  rfl

-- fit includes the round condition and the query budget. mass is scaled
-- by 2^k, and need only be correct on functions with feasible trees.
def score (fit : (X → Bool) → Prop) (mass : (X → Bool) → Nat)
    (f : X → Bool) (i : Nat) :=
  ∃ g, fit g ∧ below g f ∧
    (i = 2 * mass g ∨ (i = 2 * mass g + 1 ∧ gap g f))

theorem parity {fit : (X → Bool) → Prop} {mass : (X → Bool) → Nat}
    (strict : ∀ g f, fit g → fit f → below g f → gap g f → mass g < mass f)
    {f : X → Bool} {i : Nat} (ok : score fit mass f i)
    (top : ∀ j, score fit mass f j → j ≤ i) : fit f ↔ i % 2 = 0 := by
  obtain ⟨g,h,l,x⟩ := ok
  constructor
  · intro p
    have hi := top _ ⟨f,p,fun _ t => t,Or.inl rfl⟩
    rcases x with e|⟨e,u⟩
    · omega
    have := strict g f h p l u
    omega
  intro e
  by_cases s : g = f
  · exact s ▸ h
  have hi := top _ ⟨g,h,l,Or.inr ⟨rfl,different l s⟩⟩
  rcases x with a|⟨a,_⟩ <;> omega

theorem scoreLimit {fit : (X → Bool) → Prop} {mass : (X → Bool) → Nat}
    {f : X → Bool} {m i : Nat} (bound : ∀ g, fit g → below g f → mass g < m)
    (ok : score fit mass f i) : i < 2*m := by
  obtain ⟨g,h,l,e⟩ := ok
  have := bound g h l
  rcases e with a|⟨a,_⟩ <;> omega


-- Derive the strict ordering needed by parity from unnormalised counts.
def count (g : X → Bool) : List X → Nat
  | [] => 0
  | x::l => (g x).toNat + count g l

theorem counts {g f : X → Bool} (h : below g f) (l : List X) :
    count g l ≤ count f l ∧
    (∀ x ∈ l, f x = true → g x = false → count g l < count f l) := by
  induction l with
  | nil => simp [count]
  | cons x l ih =>
    have e := h x
    have m := ih.1
    simp only [count]
    constructor
    · cases a : g x <;> cases b : f x <;> simp_all <;> omega
    intro y mem fy gy
    rcases List.mem_cons.mp mem with rfl|p
    · simp only [fy,gy,Bool.toNat_false,Bool.toNat_true]
      omega
    have gt := ih.2 y p fy gy
    have s : (g x).toNat ≤ (f x).toNat := by
      cases a : g x <;> cases b : f x <;> simp_all
    omega

theorem strictMass {g f : X → Bool} {d m n : Nat} (l : List X) (all : ∀ x, x ∈ l)
    (scaleG : count g l = d*m) (scaleF : count f l = d*n)
    (h : below g f) (miss : gap g f) : m < n := by
  obtain ⟨x,fx,gx⟩ := miss
  have t := (counts h l).2 x (all x) fx gx
  rw [scaleG,scaleF] at t
  exact Nat.lt_of_not_ge fun e => Nat.not_le_of_gt t (Nat.mul_le_mul_left d e)

-- Two evaluations recognize a given coordinate of a monotone column.
theorem projection {I : Type} [DecidableEq I] (f : (I → Bool) → Bool)
    (mono : ∀ x y, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (i : I) :
    (∀ x, f x = x i) ↔
      f (fun j => decide (j = i)) = true ∧ f (fun j => decide (j ≠ i)) = false := by
  constructor
  · intro e
    simp [e]
  rintro ⟨p,q⟩ x
  cases v : x i
  · cases h : f x
    · rfl
    have := mono x (fun j => decide (j ≠ i)) (fun j t => decide_eq_true (by rintro rfl; simp_all)) h
    exact (Bool.false_ne_true (q.symm.trans this)).elim
  exact mono _ x (by intro j e; simp only [decide_eq_true_eq] at e; exact e ▸ v) p

end CubeDepth
