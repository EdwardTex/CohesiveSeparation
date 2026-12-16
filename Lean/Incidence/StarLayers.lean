import DemandCycle

namespace StarLayers
open Cone BlockTools

variable {X Y I : Type}

structure Rule (X I : Type) where
  label : X → I
  need : I → Nat
  floor : I → Nat

variable (R : Rule X I) (E : Y → X → Prop)

def centers (S : X → Prop) (y : Y) (i : I) :=
  Many (R.need i) (fun x => E y x ∧ R.label x = i ∧ S x)

def feasible (S : X → Prop) (T : Y → Prop) :=
  (∀ x, S x → Many (R.floor (R.label x)) (fun y => E y x ∧ T y)) ∧
  (∀ y, T y → ∀ i, centers R E S y i)

def leaf (x : X) := ∃ S T, feasible R E S T ∧ S x
def center (y : Y) := ∃ S T, feasible R E S T ∧ T y

theorem greatest : feasible R E (leaf R E) (center R E) := by
  constructor
  · rintro x ⟨S,T,h,s⟩
    exact mono (fun y p => ⟨p.1,S,T,h,p.2⟩) (h.1 x s)
  · rintro y ⟨S,T,h,t⟩ i
    exact mono (fun x p => ⟨p.1,p.2.1,S,T,h,p.2.2⟩) (h.2 y t i)

-- A projected set of live records determines all retained vertices.
def supported (T : Y → Prop) (x : X) :=
  Many (R.floor (R.label x)) (fun y => E y x ∧ T y)

def hyper (T : Y → Prop) := ∀ y, T y → ∀ i, centers R E (supported R E T) y i

theorem project (T : Y → Prop) : hyper R E T ↔ ∃ S, feasible R E S T := by
  constructor
  · intro h
    exact ⟨supported R E T,fun _ p => p,h⟩
  · rintro ⟨S,h⟩ y t i
    exact mono (fun x p => ⟨p.1,p.2.1,h.1 x p.2.2⟩) (h.2 y t i)

theorem records (y : Y) : center R E y ↔ ∃ T, hyper R E T ∧ T y := by
  constructor
  · rintro ⟨S,T,h,t⟩
    exact ⟨T,(project R E T).mpr ⟨S,h⟩,t⟩
  · rintro ⟨T,h,t⟩
    obtain ⟨S,p⟩ := (project R E T).mp h
    exact ⟨S,T,p,t⟩

theorem vertices (x : X) : leaf R E x ↔ supported R E (center R E) x := by
  constructor
  · exact (greatest R E).1 x
  · intro p
    have h := (project R E _).mpr ⟨_,greatest R E⟩
    exact ⟨_,center R E,⟨fun _ q => q,h⟩,p⟩

def full (y : Y) (i : I) := Many (R.need i) (fun x => E y x ∧ R.label x = i)

theorem raw {y} (h : center R E y) (i : I) : full R E y i :=
  mono (fun _ q => ⟨q.1,q.2.1⟩) ((greatest R E).2 y h i)

theorem block {b : Nat} (bound : ∀ i, R.floor i ≤ b) {y : Y}
    (m : Many b (fun z => ∀ x, E z x ↔ E y x)) (f : ∀ i, full R E y i) :
    center R E y ∧ ∀ x, E y x → leaf R E x := by
  let T := fun z => ∀ x, E z x ↔ E y x
  have h : feasible R E (E y) T := by
    constructor
    · intro x e
      exact weaken (bound _) (mono (fun z t => ⟨(t x).mpr e,t⟩) m)
    · intro z t i
      exact mono (fun x p => ⟨(t x).mpr p.1,p.2,p.1⟩) (f i)
  exact ⟨⟨_,_,h,fun _ => Iff.rfl⟩,fun x e => ⟨_,_,h,e⟩⟩

variable (i : I)
def ready (y : Y) := ∀ j, j ≠ i → full R E y j

def baseLeaf (x : X) :=
  R.label x = i ∧ Many (R.floor i) (fun y => E y x ∧ ready R E i y)

def active (y : Y) := ready R E i y ∧ ∃ x, E y x ∧ baseLeaf R E i x

def accept (x : X) := baseLeaf R E i x ∨
  (R.label x ≠ i ∧ ∃ y, E y x ∧ active R E i y)

theorem direct (a : R.need i = 1) (b : ∀ j, j ≠ i → R.floor j = 1) :
    feasible R E (accept R E i) (active R E i) := by
  constructor
  · rintro x (⟨c,h⟩|⟨d,y,e,t⟩)
    · rw [c]
      exact mono (fun y p => ⟨p.1,p.2,x,p.1,c,h⟩) h
    · rw [b _ d]
      exact ⟨fun _ => y,fun _ => ⟨e,t⟩,fun r s _ => Fin.ext (by omega)⟩
  · intro y p j
    by_cases eq : j = i
    · subst j
      obtain ⟨x,e,h⟩ := p.2
      unfold centers
      rw [a]
      exact ⟨fun _ => x,fun _ => ⟨e,h.1,Or.inl h⟩,fun r s _ => Fin.ext (by omega)⟩
    · exact mono (fun x q => ⟨q.1,q.2,Or.inr ⟨fun h => eq (q.2.symm.trans h),y,q.1,p⟩⟩)
        (p.1 j eq)

theorem baseExact (a : R.need i = 1) (b : ∀ j, j ≠ i → R.floor j = 1)
    {x : X} (c : R.label x = i) : leaf R E x ↔ baseLeaf R E i x := by
  constructor
  · intro p
    have m := (greatest R E).1 _ p
    rw [c] at m
    exact ⟨c,mono (fun y q => ⟨q.1,fun j _ => raw R E q.2 j⟩) m⟩
  · exact fun h => ⟨_,_,direct R E i a b,Or.inl h⟩

theorem activeExact (a : R.need i = 1) (b : ∀ j, j ≠ i → R.floor j = 1) (y : Y) :
    center R E y ↔ active R E i y := by
  constructor
  · intro p
    have m := (greatest R E).2 _ p i
    unfold centers at m
    rw [a] at m
    obtain ⟨f,h,_⟩ := m
    have q := h 0
    exact ⟨fun j _ => raw R E p j,_,q.1,(baseExact R E i a b q.2.1).mp q.2.2⟩
  · exact fun h => ⟨_,_,direct R E i a b,h⟩

end StarLayers
