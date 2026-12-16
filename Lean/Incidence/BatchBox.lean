import CoupleDecode
import CoupleTrace

namespace BatchBox
open DeltaFamily ForkCover CoupleGraph CoupleTrace
variable {V : Type} {req base cur : Family V} {F E : SetOf V}

def alone (base : Family V) (F G : SetOf V) := base G ∨ G = F

-- Even when E is absent, its proper traces suffice for the clean edge.
theorem boundary (ne : F ≠ E) (sep : apart F E)
    (uniform : ∀ G, req G → sub E G → G = E) :
    edge req base F E ↔
      ∀ x, E x → active req (alone base F) (union F (drop E x)) := by
  constructor
  · intro h x m G r s
    by_cases eq : G = F
    · exact .inr eq
    have other : G ≠ E := by
      intro e
      subst G
      exact (s x m).elim (sep x m) (fun k => k.2 rfl)
    exact .inl (h.2 G r (fun y a => (s y a).imp_right And.left) eq other)
  intro h
  refine ⟨ne,?_⟩
  intro G r s f d
  have miss : ∃ x, E x ∧ ¬G x := by
    apply Classical.byContradiction
    intro no
    exact d (uniform _ r fun x a => Classical.byContradiction fun m => no ⟨x,a,m⟩)
  obtain ⟨x,m,n⟩ := miss
  exact (h x m G r (fun y a => (s y a).imp_right
    (fun u => ⟨u,fun e => n (e ▸ a)⟩))).resolve_right f

-- Reconstruct the row's original link from its births and earlier holes.
def replay (req base cur : Family V) (F T : SetOf V) :=
  (∃ C, birth (active req cur) F C ∧ sub T C) ∧
    ∀ G, mask req base cur F G → ¬ sub G (union F T)

theorem snapshot (le : ∀ G, base G → cur G) (now : cur F)
    (ext : RidgeRead.complete (active req cur)) (T : SetOf V) :
    active req (alone base F) (union F T) ↔ replay req base cur F T := by
  constructor
  · intro h
    have good : active req cur (union F T) := by
      intro G r t
      exact (h G r t).elim (le G) (fun e => e.symm ▸ now)
    obtain ⟨C,m,s⟩ := ext _ good
    refine ⟨⟨C,birthIff.mpr ⟨m,fun x a => s x (.inl a)⟩,fun x a => s x (.inr a)⟩,?_⟩
    intro G g u
    exact (h G g.1.1 u).elim g.1.2.2.1 g.1.2.2.2
  rintro ⟨⟨C,m,s⟩,n⟩ G r u
  obtain ⟨a,b⟩ := birthIff.mp m
  have t : sub G C := fun x h => (u x h).elim (b x) (s x)
  by_cases h : base G
  · exact .inl h
  by_cases e : G = F
  · exact .inr e
  exact False.elim (n G ⟨⟨r,a.1 G r t,h,e⟩,fun H i z =>
    a.1 H i fun x l => (z x l).elim (b x) (t x)⟩ u)

-- Positions assigned the same type have the same facet bits. The name
-- of each point used by a historical hole is also tested for equality.
def like (req base cur : Family V) (F : SetOf V) (x y : V) :=
  (∀ C, birth (active req cur) F C → (C x ↔ C y)) ∧
  (∀ G, mask req base cur F G → ∀ z, G z → (x = z ↔ y = z))

def imageAt {I : Type} (t : I → V) (keep : SetOf I) : SetOf V :=
  fun v => ∃ i, keep i ∧ t i = v

theorem transport {I : Type} {u v : I → V}
    (h : ∀ i, like req base cur F (u i) (v i)) (keep : SetOf I)
    (good : replay req base cur F (imageAt u keep)) :
    replay req base cur F (imageAt v keep) := by
  obtain ⟨⟨C,c,s⟩,n⟩ := good
  constructor
  · refine ⟨C,c,?_⟩
    rintro _ ⟨i,m,rfl⟩
    exact ((h i).1 C c).mp (s _ ⟨i,m,rfl⟩)
  intro G g z
  apply n G g
  intro x m
  rcases z x m with a|⟨i,k,t⟩
  · exact .inl a
  · exact .inr ⟨i,k,((h i).2 G g x m).mpr t⟩

theorem constantOnBox {I : Type} {u v : I → V}
    (h : ∀ i, like req base cur F (u i) (v i)) (keep : SetOf I) :
    replay req base cur F (imageAt u keep) ↔ replay req base cur F (imageAt v keep) := by
  refine ⟨transport h keep,transport (fun i => ?_) keep⟩
  exact ⟨fun C c => ((h i).1 C c).symm,fun G g x m => ((h i).2 G g x m).symm⟩

-- Representatives need not be distinct, even if the queried points are.
theorem fixedRow (le : ∀ G, base G → cur G) (now : cur F)
    (ext : RidgeRead.complete (active req cur)) (ne : F ≠ E) (sep : apart F E)
    (uniform : ∀ G, req G → sub E G → G = E)
    (rep : {x // E x} → V)
    (h : ∀ i, like req base cur F i.val (rep i)) :
    edge req base F E ↔
      ∀ x, E x → replay req base cur F (imageAt rep (fun i => i.val ≠ x)) := by
  rw [boundary ne sep uniform]
  have test (x : V) : active req (alone base F) (union F (drop E x)) ↔
      replay req base cur F (imageAt rep (fun i => i.val ≠ x)) := by
    rw [snapshot le now ext, ← constantOnBox (u := fun i => i.val) h]
    have eq : drop E x = imageAt (fun i : {v // E v} => i.val) (fun i => i.val ≠ x) := by
      funext v
      apply propext
      constructor
      · intro m
        exact ⟨⟨v,m.1⟩,m.2,rfl⟩
      · rintro ⟨i,k,rfl⟩
        exact ⟨i.property,k⟩
    rw [eq]
  exact ⟨fun s x m => (test x).mp (s x m),fun s x m => (test x).mpr (s x m)⟩

end BatchBox
