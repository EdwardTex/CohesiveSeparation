import Std

namespace RecipeCap

variable {A : Type}
abbrev Bag (A : Type) := A → Nat
def sub (v w : Bag A) := ∀ a, v a ≤ w a
def mass (L : List A) (v : Bag A) := (L.map v).sum
def cap (n : Nat) (v : Bag A) : Bag A := fun a => min (v a) n
def minimal (F : Bag A → Prop) (v : Bag A) :=
  F v ∧ ∀ w, F w → sub w v → sub v w
def bounded (F : Bag A → Prop) (n : Nat) :=
  ∀ v, minimal F v → ∀ a, v a ≤ n
def mono (F : Bag A → Prop) := ∀ v w, F v → sub v w → F w

variable {v w : Bag A} {F : Bag A → Prop} {n : Nat}

theorem massLe (L : List A) (le : sub v w) : mass L v ≤ mass L w := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (le a) ih

theorem gap (L : List A) {a : A} (m : a ∈ L) (le : sub v w) :
    mass L v + w a ≤ mass L w + v a := by
  induction L with
  | nil => contradiction
  | cons b l ih =>
    have t := massLe l le
    have u := le b
    simp only [mass,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp m with rfl|p
    · omega
    have h := ih p
    omega

theorem basis (L : List A) (all : ∀ a, a ∈ L) (h : F v) :
    ∃ u, minimal F u ∧ sub u v := by
  suffices ∀ k w, mass L w = k → F w → ∃ u, minimal F u ∧ sub u w from
    this _ v rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w eq good
    by_cases done : minimal F w
    · exact ⟨w,done,fun _ => Nat.le_refl _⟩
    have bad : ¬ ∀ z, F z → sub z w → sub w z := fun p => done ⟨good,p⟩
    obtain ⟨z,r⟩ := Classical.not_forall.mp bad
    have g := (Classical.not_imp.mp r)
    have d := Classical.not_imp.mp g.2
    obtain ⟨a,p⟩ := Classical.not_forall.mp d.2
    have b := gap L (all a) d.1
    obtain ⟨u,e,f⟩ := ih (mass L z) (by omega) z rfl g.1
    exact ⟨u,e,fun j => Nat.le_trans (f j) (d.1 j)⟩

-- Every lost event of a recipe comes with n interchangeable old copies.
theorem preserve (L : List A) (all : ∀ a, a ∈ L) (mon : mono F) (b : bounded F n)
    (h : F v) (copy : ∀ a, v a ≤ w a ∨ n ≤ w a) : F w := by
  obtain ⟨u,m,l⟩ := basis L all h
  exact mon u w m.1 fun a => (copy a).elim
    (Nat.le_trans (l a)) (Nat.le_trans (b u m a))

theorem criterion (L : List A) (all : ∀ a, a ∈ L) (mon : mono F) :
    bounded F n ↔ ∀ z, F z → F (cap n z) := by
  constructor
  · intro b z g
    apply preserve L all mon b g
    intro a
    simp only [cap]
    omega
  intro h z m a
  have k := m.2 _ (h z m.1) (fun i => Nat.min_le_left (z i) n) a
  exact Nat.le_trans k (Nat.min_le_right (z a) n)

theorem tight (m : minimal F v) (l : sub w v) : F w ↔ w = v := by
  constructor
  · intro p
    exact funext fun a => Nat.le_antisymm (l a) (m.2 w p l a)
  rintro rfl
  exact m.1

theorem requireAll (m : minimal F v) (l : sub w v) (h : F w)
    {C : Type} (ports : C → A) (live : C → Prop)
    (lost : ∀ i, ¬ live i → w (ports i) < v (ports i)) : ∀ i, live i :=
  fun i => Classical.byContradiction fun d => Nat.not_lt_of_ge (m.2 w h l _) (lost i d)

-- Exterior objects are present in both snapshots. Their admissibility
-- test is fixed, but it sees different support vectors. The caller
-- supplies the old support counted inside the exterior restriction.
theorem exterior {O : Type} (L : List A) (all : ∀ a, a ∈ L)
    (ok : O → Bag A → Prop) (outside before after : O → Prop)
    (old : (O → Prop) → O → Bag A) (post : O → Bag A)
    (greatest : ∀ S : O → Prop, (∀ x, S x → outside x ∧ ok x (old S x)) →
      ∀ x, S x → before x)
    (retained : ∀ x, before x → after x)
    (accept : ∀ x, outside x → after x → ok x (post x))
    (tests : ∀ x, outside x → mono (ok x) ∧ bounded (ok x) n)
    (copies : ∀ x, outside x → after x → ∀ i,
      post x i ≤ old (fun y => outside y ∧ after y) x i ∨
      n ≤ old (fun y => outside y ∧ after y) x i) :
    ∀ x, outside x → (after x ↔ before x) := by
  let S := fun y => outside y ∧ after y
  have feasible : ∀ x, S x → outside x ∧ ok x (old S x) := by
    rintro x ⟨out,h⟩
    obtain ⟨mon,b⟩ := tests x out
    exact ⟨out,preserve L all mon b (accept x out h) (copies x out h)⟩
  exact fun x out => ⟨fun h => greatest S feasible x ⟨out,h⟩, retained x⟩

end RecipeCap
