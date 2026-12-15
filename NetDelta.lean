import PrefixEnum

/- Compare the two endpoint families directly. Changes are either
   infeasible on the other side, or feasible and owned by exactly one
   opposite incompatible maximum via greedy completion. -/
namespace NetDelta
open DeltaFamily PrefixEnum
variable {V : Type} {P Q : Family V} {S T : SetOf V} {D : List V}

def change (P Q : Family V) (S : SetOf V) := maximal P S ∧ ¬maximal Q S
def direct (P Q : Family V) (S : SetOf V) := maximal P S ∧ ¬Q S
def inside (P : Family V) (T : SetOf V) :=
  maximal (fun A => P A ∧ sub A T)
def child (P Q : Family V) (D : List V) (T S : SetOf V) :=
  direct Q P T ∧ inside P T S ∧ maximal P S ∧ greedy Q D S = T

theorem complete (h : hereditary Q) (all : ∀ x, x ∈ D) (p : Q S) :
    maximal Q (greedy Q D S) ∧ sub S (greedy Q D S) := by
  obtain ⟨a,b,_,m⟩ := closure h D p
  refine ⟨⟨a,?_⟩,b⟩
  intro A q s x u
  exact m x (all x) (h _ A (fun y r => r.elim (s _) (fun e => e.symm ▸ u)) q)

theorem generate (h : hereditary Q) (all : ∀ x, x ∈ D) (l : change P Q S)
    (p : Q S) : child P Q D (greedy Q D S) S := by
  obtain ⟨m,e⟩ := complete h all p
  have n : ¬P (greedy Q D S) := by
    intro q
    exact l.2 ((antisym e (l.1.2 _ q e)).symm ▸ m)
  exact ⟨⟨m,n⟩,⟨⟨l.1.1,e⟩,fun _ v => l.1.2 _ v.1⟩,l.1,rfl⟩

theorem decode (h : hereditary Q) (a : child P Q D T S) : change P Q S ∧ Q S := by
  obtain ⟨⟨m,n⟩,u,b,_⟩ := a
  exact ⟨⟨b,fun z => n ((antisym u.1.2 (z.2 _ m.1 u.1.2)) ▸ b.1)⟩,
    h _ _ u.1.2 m.1⟩

theorem classify (h : hereditary Q) (all : ∀ x, x ∈ D) :
    change P Q S ↔ direct P Q S ∨ ∃ T, child P Q D T S := by
  constructor
  · intro l
    by_cases p : Q S
    · exact .inr ⟨_,generate h all l p⟩
    exact .inl ⟨l.1,p⟩
  · rintro (a|⟨_,a⟩)
    · exact ⟨a.1,fun t => a.2 t.1⟩
    exact (decode h a).1

theorem unique {U : SetOf V} (a : child P Q D T S) (b : child P Q D U S) : T = U :=
  a.2.2.2.symm.trans b.2.2.2

/- On a fixed opposite solution T, each ban is a product of choices.
   To avoid all forbidden sets in one group, keep the solution in
   one of its masks. An empty group cannot be satisfied. -/
abbrev Masks (V : Type) := List (List (SetOf V))
def fits (M : Masks V) (A : SetOf V) :=
  ∀ L ∈ M, ∃ R ∈ L, sub A R
def pool (T : SetOf V) : Masks V → List (SetOf V)
  | [] => [T]
  | L :: M => L.flatMap fun R => (pool T M).map (fun B x => B x ∧ R x)

theorem sound {M : Masks V} (a : S ∈ pool T M) : sub S T ∧ fits M S := by
  induction M generalizing S with
  | nil => simp [pool] at a; exact a ▸ ⟨reflSub _,by simp [fits]⟩
  | cons L M ih =>
    obtain ⟨R,r,t⟩ := List.mem_flatMap.mp a
    obtain ⟨B,b,rfl⟩ := List.mem_map.mp t
    obtain ⟨s,g⟩ := ih b
    refine ⟨fun x m => s _ m.1,?_⟩
    intro F u
    rcases List.mem_cons.mp u with rfl|p
    · exact ⟨R,r,fun _ v => v.2⟩
    obtain ⟨A,l,e⟩ := g F p
    exact ⟨A,l,fun _ v => e _ v.1⟩

theorem cover {M : Masks V} (s : sub S T) (g : fits M S) :
    ∃ B ∈ pool T M, sub S B := by
  induction M with
  | nil => exact ⟨T,by simp [pool],s⟩
  | cons L M ih =>
    obtain ⟨R,r,t⟩ := g L (by simp)
    obtain ⟨B,b,e⟩ := ih (fun F u => g F (List.mem_cons_of_mem _ u))
    exact ⟨fun x => B x ∧ R x,List.mem_flatMap.mpr
      ⟨R,r,List.mem_map.mpr ⟨B,b,rfl⟩⟩,fun _ v => ⟨e _ v,t _ v⟩⟩

theorem recover {M : Masks V} (ok : ∀ A, sub A T → (P A ↔ fits M A))
    (m : inside P T S) : S ∈ pool T M := by
  obtain ⟨B,b,e⟩ := cover m.1.2 ((ok _ m.1.2).mp m.1.1)
  obtain ⟨l,g⟩ := sound b
  exact (antisym e (m.2 _ ⟨(ok _ l).mpr g,l⟩ e)).symm ▸ b

def cost : Masks V → Nat
  | [] => 1
  | L::M => L.length * cost M

theorem size (T : SetOf V) (M : Masks V) :
    (pool T M).length = cost M := by
  induction M with
  | nil => rfl
  | cons L M ih =>
    simp only [pool,cost]
    induction L with
    | nil => simp
    | cons x L il =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,il,
        List.length_cons,Nat.succ_mul,Nat.add_comm]

/- A pair xy may be forbidden itself, or forbidden in combination with
   every third point of a set Z. -/
def excludePoint (x : V) : SetOf V := fun y => y ≠ x
def avoid (Z : SetOf V) : SetOf V := fun z => ¬Z z
def group (x y : V) (Z : SetOf V) := [excludePoint x, excludePoint y, avoid Z]

theorem pair (x y : V) :
    (∃ R ∈ [excludePoint x,excludePoint y], sub S R) ↔ ¬(S x ∧ S y) := by
  have a (u : V) : sub S (excludePoint u) ↔ ¬S u :=
    ⟨fun h p => h u p rfl,fun h z p e => h (e ▸ p)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,rfl|rfl,h⟩ p
    · exact (a _).mp h p.1
    · exact (a _).mp h p.2
  · intro h
    by_cases p : S x
    · exact ⟨_,.inr rfl,(a _).mpr (fun q => h ⟨p,q⟩)⟩
    exact ⟨_,.inl rfl,(a _).mpr p⟩

theorem triple (x y : V) (Z : SetOf V) :
    (∃ R ∈ group x y Z, sub S R) ↔ ¬(S x ∧ S y ∧ ∃ z, S z ∧ Z z) := by
  constructor
  · rintro ⟨R,m,h⟩ ⟨a,b,z,u,v⟩
    simp [group] at m
    rcases m with rfl|rfl|rfl
    · exact h _ a rfl
    · exact h _ b rfl
    · exact h z u v
  · intro n
    by_cases p : S x ∧ S y
    · exact ⟨avoid Z,by simp [group],fun z u v => n ⟨p.1,p.2,z,u,v⟩⟩
    obtain ⟨R,r,h⟩ := (pair x y).mpr p
    exact ⟨R,by simp [group] at *; grind,h⟩
end NetDelta
