import BlockTools

namespace SoloQuota
open Cone
variable {V : Type} {A B : V → (V → Prop) → Prop}

def good (A : V → (V → Prop) → Prop) (S : V → Prop) :=
  ∀ v, S v → A v S

def live (A : V → (V → Prop) → Prop) (v : V) :=
  ∃ S, good A S ∧ S v

def increasing (A : V → (V → Prop) → Prop) :=
  ∀ v S T, (∀ w, S w → T w) → A v S → A v T

-- A local rule can change arbitrarily on a region already safe.
theorem shield (inc : increasing A) {zone U : V → Prop}
    (safe : good A U) (all : ∀ v, zone v → U v)
    (outside : ∀ v S, ¬zone v → B v S → A v S) {q : V} :
    live B q → live A q := by
  rintro ⟨S,g,m⟩
  refine ⟨fun v => U v ∨ S v,?_,Or.inr m⟩
  intro v h
  by_cases d : U v
  · exact inc v U _ (fun _ => Or.inl) (safe v d)
  · exact inc v S _ (fun _ => Or.inr) (outside v S (fun z => d (all v z))
      (g v (h.resolve_left d)))

-- On the retained part, surplus service is exactly the offset.
def rule (load : V → (V → Prop) → Nat) (k : Nat) (v : V) (S : V → Prop) :=
  k ≤ load v S

theorem shift {inside : V → Prop} {raw total : V → (V → Prop) → Nat}
    {cut extend : (V → Prop) → V → Prop} {k d : Nat}
    (onCut : ∀ S v, inside v → (cut S v ↔ S v))
    (onExt : ∀ S v, inside v → S v → extend S v)
    (closed : ∀ S v, cut S v → inside v)
    (upper : ∀ S, good (rule total (k+d)) S → ∀ v, inside v → S v →
      total v S ≤ raw v (cut S) + d)
    (lower : ∀ S, good (rule raw k) S → ∀ v, extend S v →
      k+d ≤ total v (extend S)) {q : V} (hq : inside q) :
    live (rule total (k+d)) q ↔ live (rule raw k) q := by
  constructor
  · rintro ⟨S,g,m⟩
    refine ⟨cut S,?_,(onCut S _ hq).mpr m⟩
    intro v r
    have i := closed _ _ r
    have t := (onCut _ _ i).mp r
    exact Nat.le_of_add_le_add_right (Nat.le_trans (g v t) (upper _ g _ i t))
  · rintro ⟨S,g,m⟩
    exact ⟨extend S,lower S g,onExt _ _ hq m⟩

-- With row quota one, a column's whole raw degree is observable.
def quota {R C : Type} (G : R → C → Prop) (b : Nat) (y : C) :=
  ∃ L : R → Prop, ∃ D : C → Prop, D y ∧
    (∀ r, L r → ∃ c, D c ∧ G r c) ∧
    ∀ c, D c → Many b (fun r => L r ∧ G r c)

theorem axis {R C : Type} {G : R → C → Prop} {b : Nat} {y : C} :
    quota G b y ↔ Many b (fun r => G r y) := by
  constructor
  · rintro ⟨_,_,h,_,t⟩
    exact BlockTools.mono (fun _ m => m.2) (t y h)
  · intro h
    refine ⟨fun r => G r y,fun c => c = y,rfl,fun _ m => ⟨y,rfl,m⟩,?_⟩
    rintro c rfl
    exact BlockTools.mono (fun _ m => ⟨m,m⟩) h

theorem axisChange {R C : Type} {G H : R → C → Prop} {b : Nat} {x : R} {y : C}
    (old : Many b (fun r => G r y)) (limit : ¬Many (b+1) (fun r => G r y))
    (missing : ¬ G x y) (insert : H x y) (more : ∀ r, G r y → H r y) :
    quota H (b+1) y ∧ ¬quota G (b+1) y := by
  rw [axis,axis]
  refine ⟨BlockTools.mono ?_ (BlockTools.addOne x old missing),limit⟩
  rintro r (rfl | h)
  · exact insert
  · exact more _ h

end SoloQuota
