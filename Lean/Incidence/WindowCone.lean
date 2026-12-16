import ForkCone

namespace WindowCone
open DeltaFamily
variable {V : Type} {E : SetOf V} {oldLive newLive : Family V}

def shadow (live : Family V) (A : SetOf V) :=
  ∃ B, live B ∧ sub A B

-- Require equality of downward closures on every set missing an endpoint.
-- It is stronger than equality of old object bits.
def stable (E : SetOf V) (L R : Family V) :=
  ∀ A, ¬sub E A → (shadow R A ↔ shadow L A)

theorem replace (keep : ∀ A, oldLive A → newLive A)
    (fixed : ∀ A, newLive A → ¬sub E A → oldLive A)
    (spare : ∀ A, newLive A → sub E A → ∀ x, E x → shadow oldLive (drop A x)) :
    stable E oldLive newLive := by
  intro B b
  constructor
  · rintro ⟨A,a,s⟩
    by_cases e : sub E A
    · have t : ∃ x, E x ∧ ¬B x := by
        apply Classical.byContradiction
        intro no
        exact b fun x h => Classical.byContradiction fun u => no ⟨x,h,u⟩
      obtain ⟨x,m,n⟩ := t
      obtain ⟨T,k,d⟩ := spare A a e x m
      exact ⟨T,k,fun y h => d y ⟨s y h,fun q => n (q ▸ h)⟩⟩
    exact ⟨A,fixed A a e,s⟩
  · rintro ⟨A,a,s⟩
    exact ⟨A,keep A a,s⟩

def base (A : SetOf (Option V)) : SetOf V := fun x => A (some x)
def core (E : SetOf V) : SetOf (Option V) := fun x => ∃ y, E y ∧ x = some y

-- For predicates rejecting zero, ForkCone.project and ForkCone.apex
-- give exactly the following two directions on the rank-r layer.
structure Lift (L : Family V) (R : Family (Option V)) (small : SetOf (Option V) → Prop) : Prop where
  size : ∀ T, R T → ∀ A, sub A T → small A
  down : ∀ T, R T → shadow L (base T)
  up : ∀ A, small A → ∀ T, L T → sub (base A) T → shadow R A

theorem coneShadow {L : Family V} {R : Family (Option V)} {small : SetOf (Option V) → Prop}
    (c : Lift L R small) (A : SetOf (Option V)) :
    shadow R A ↔ small A ∧ shadow L (base A) := by
  constructor
  · rintro ⟨T,t,s⟩
    obtain ⟨B,b,u⟩ := c.down T t
    exact ⟨c.size _ t _ s,B,b,fun x m => u x (s _ m)⟩
  · rintro ⟨a,T,t,s⟩
    exact c.up A a T t s

theorem apex {L R : Family (Option V)} {small : SetOf (Option V) → Prop}
    (h : stable E oldLive newLive) (p : Lift oldLive L small) (q : Lift newLive R small) :
    stable (core E) L R := by
  intro A n
  have t : ¬sub E (base A) := by
    intro x
    apply n
    rintro _ ⟨v,m,rfl⟩
    exact x v m
  rw [coneShadow p,coneShadow q,h _ t]

-- If zero is accepted, apex objects project to the lower rank.
-- For sets containing the apex, use the lower layer and for all
-- other sets use the union of the two projected shadows.
def allShadow (hi lo : Family V) (A : SetOf (Option V)) :=
  shadow lo (base A) ∨ (¬A none ∧ shadow hi (base A))

theorem acceptZero {L R : Family V} (a : stable E oldLive newLive) (b : stable E L R)
    (A : SetOf (Option V)) (n : ¬sub (core E) A) :
    allShadow newLive R A ↔ allShadow oldLive L A := by
  have t : ¬sub E (base A) := by
    intro x
    apply n
    rintro _ ⟨v,m,rfl⟩
    exact x v m
  unfold allShadow
  rw [a _ t,b _ t]

end WindowCone
