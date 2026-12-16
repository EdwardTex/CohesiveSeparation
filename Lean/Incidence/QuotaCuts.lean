import Std

namespace QuotaCuts

variable {A : Type} {k : A → A → Nat} {a b : A} {t : Nat}

inductive Route (k : A → A → Nat) : A → A → Prop where
  | arc {u v} : 0 < k u v → Route k u v
  | push {u v w} : Route k u v → 0 < k v w → Route k u w

def cycle (k : A → A → Nat) (a : A) := Route k a a
def used (k : A → A → Nat) (a : A) := ∃ h, 0 < k h a
def down (k : A → A → Nat) (R : A → Prop) (a : A) := ∃ h, R h ∧ Route k h a
def safe (k : A → A → Nat) (R : A → Prop) (t : Nat) :=
  ∀ a, R a → ∀ b, k a b ≤ t

variable {R S : A → Prop}

theorem extend (h : down k R a) (e : 0 < k a b) : down k R b := by
  obtain ⟨z,p,r⟩ := h
  exact ⟨z,p,.push r e⟩

theorem endpoint (h : down k R a) : used k a := by
  obtain ⟨z,p,r⟩ := h
  cases r with
  | arc e => exact ⟨_,e⟩
  | push _ e => exact ⟨_,e⟩

theorem starts (cyclic : ∀ a, R a → cycle k a) (h : R a) : down k R a :=
  ⟨a,h,cyclic a h⟩

theorem narrow (h : safe k S t) (sub : ∀ i, R i → S i) : safe k R t :=
  fun i d => h i (sub i d)

theorem hierarchy (cyclic : ∀ a, R a → cycle k a) :
    (safe k (used k) t → safe k (down k R) t) ∧
    (safe k (down k R) t → safe k R t) :=
  ⟨fun h => narrow h (fun _ => endpoint), fun h => narrow h (fun _ => starts cyclic)⟩

theorem witness (h : ¬safe k R t) : ∃ u v, R u ∧ t < k u v := by
  obtain ⟨u,d⟩ := Classical.not_forall.mp h
  obtain ⟨g,q⟩ := Classical.not_imp.mp d
  obtain ⟨v,m⟩ := Classical.not_forall.mp q
  exact ⟨u,v,g,by omega⟩

theorem twoSteps (h : ¬safe k (used k) t) :
    ∃ z u v, 0 < k z u ∧ t < k u v := by
  obtain ⟨u,v,⟨z,e⟩,m⟩ := witness h
  exact ⟨z,u,v,e,m⟩

theorem routed (h : ¬safe k (down k R) t) :
    ∃ z u v, R z ∧ Route k z u ∧ t < k u v := by
  obtain ⟨u,v,⟨z,p,d⟩,m⟩ := witness h
  exact ⟨z,u,v,p,d,m⟩

theorem upstream (closed : ∀ i j, S i → 0 < k i j → S j)
    (h : Route k a b) (first : S a) : S b := by
  induction h with
  | arc p => exact closed _ _ first p
  | push _ e ih => exact closed _ _ ih e

theorem least (inside : ∀ i, R i → S i)
    (closed : ∀ i j, S i → 0 < k i j → S j)
    (d : down k R a) : S a := by
  obtain ⟨z,h,r⟩ := d
  exact upstream closed r (inside z h)

end QuotaCuts
