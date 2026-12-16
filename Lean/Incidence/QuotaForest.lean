import Std

namespace QuotaForest

variable {V : Type}

-- For one source and one colour, a live contact is represented either
-- directly by a seed or by an older contact and a timestamped child link.
-- 'edge' is the shared append-only forest, seen through the local cutoffs.
structure View (V : Type) where
  live : V → Prop
  seed : V → Prop
  edge : V → V → Prop
  born : V → Nat

def valid (f : View V) :=
  (∀ x, f.live x ↔ f.seed x ∨ ∃ y, f.live y ∧ f.edge y x) ∧
  (∀ x y, f.edge y x → f.born y < f.born x) ∧
  (∀ x y, f.edge y x → ¬f.seed x) ∧
  (∀ x y z, f.edge y x → f.edge z x → y = z)

inductive Walk (f : View V) : V → Prop where
  | root {x} : f.seed x → Walk f x
  | next {x y} : Walk f y → f.edge y x → Walk f x

variable {f : View V} {x r : V}

theorem correct (h : valid f) (v : V) : Walk f v ↔ f.live v := by
  constructor
  · intro t
    induction t with
    | root s => exact (h.1 _).mpr (.inl s)
    | next _ e ih => exact (h.1 _).mpr (.inr ⟨_,ih,e⟩)
  · suffices ∀ n a, f.born a = n → f.live a → Walk f a from this _ v rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro a rfl live
      rcases (h.1 a).mp live with s|⟨y,u,e⟩
      · exact .root s
      · exact .next (ih _ (h.2.1 _ _ e) y rfl u) e

theorem rootOnly (h : valid f) (s : f.seed x) : ¬∃ y, f.edge y x :=
  fun ⟨_,e⟩ => h.2.2.1 _ _ e s

theorem unique (h : valid f) {y z : V} (a : f.edge y x) (b : f.edge z x) : y = z :=
  h.2.2.2 _ _ _ a b

-- An activation of a child whose parent is in this row. The birth
-- ranking can be chosen once for the entire history.
def attach (f : View V) (r x : V) : View V :=
  { f with live := fun w => w = x ∨ f.live w
           edge := fun v w => f.edge v w ∨ (v = r ∧ w = x) }

theorem activate (h : valid f) (old : f.live r) (later : f.born r < f.born x)
    (noIn : ∀ y, ¬f.edge y x) (noOut : ∀ y, ¬f.edge x y) (dead : ¬f.live x) :
    valid (attach f r x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    constructor
    · rintro (rfl|l)
      · exact .inr ⟨r,.inr old,.inr ⟨rfl,rfl⟩⟩
      rcases (h.1 w).mp l with s|⟨y,g,e⟩
      · exact .inl s
      · exact .inr ⟨y,.inr g,.inl e⟩
    rintro (s|⟨y,g,e⟩)
    · exact .inr ((h.1 w).mpr (.inl s))
    rcases e with e|⟨_,eq⟩
    · exact .inr ((h.1 w).mpr (.inr ⟨y,g.resolve_left (by rintro rfl; exact noOut _ e),e⟩))
    · exact .inl eq
  · rintro a b (e|⟨rfl,rfl⟩)
    · exact h.2.1 _ _ e
    · exact later
  · rintro a b (e|⟨_,rfl⟩)
    · exact h.2.2.1 _ _ e
    · exact fun s => dead ((h.1 _).mpr (.inl s))
  · rintro a b c e g
    rcases e with e|⟨eb,ea⟩ <;> rcases g with g|⟨gc,ga⟩
    · exact h.2.2.2 _ _ _ e g
    · exact (noIn _ (ga ▸ e)).elim
    · exact (noIn _ (ea ▸ g)).elim
    · exact eb.trans gc.symm

-- A newly inserted link to a previously live vertex starts at its
-- current child-list length. No old children are inherited.
def addSeed (f : View V) (x : V) : View V :=
  { f with live := fun w => w = x ∨ f.live w
           seed := fun w => w = x ∨ f.seed w }

theorem direct (h : valid f) (noIn : ∀ y, ¬f.edge y x) (noOut : ∀ y, ¬f.edge x y) :
    valid (addSeed f x) := by
  refine ⟨?_,h.2.1,?_,h.2.2.2⟩
  · intro a
    constructor
    · rintro (eq|l)
      · exact .inl (.inl eq)
      rcases (h.1 a).mp l with s|⟨y,g,e⟩
      · exact .inl (.inr s)
      · exact .inr ⟨y,.inr g,e⟩
    rintro ((eq|s)|⟨y,g,e⟩)
    · exact .inl eq
    · exact .inr ((h.1 a).mpr (.inl s))
    · exact .inr ((h.1 a).mpr (.inr ⟨y,g.resolve_left (by rintro rfl; exact noOut _ e),e⟩))
  · rintro a b e (rfl|s)
    · exact noIn _ e
    · exact h.2.2.1 _ _ e s

-- If a child was copied from a live contact, its live interval begins
-- at birth. The only other possibility is attachment strictly later.
theorem timestamp {parent child birth : Nat}
    (copy : child ≤ birth ↔ parent ≤ birth) (older : birth ≤ child) :
    (child = birth ∧ parent ≤ birth) ∨ (birth < child ∧ birth < parent) := by
  omega

-- Entries appended before a direct attachment are excluded, all
-- subsequent entries belong to the suffix.
theorem suffix {start : Nat} {old extra : List V} (h : start = old.length) :
    (old ++ extra).drop start = extra := by subst start; simp

end QuotaForest
