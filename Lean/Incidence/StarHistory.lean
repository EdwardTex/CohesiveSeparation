import BlockTools

/- An anchor includes a chosen point of its record. For a new occurrence
   with a clean anchor there is only one other record besides the insertion.
   Each of these two records can forbid at most one replacement. -/
namespace StarHistory
open Cone BlockTools
variable {A E I : Type}

def has (P : A → E → E → Prop) (a : A) := ∃ u v, P a u v

theorem spare {C : I → Prop} (m : Many 3 C) (i j : I) :
    ∃ r, C r ∧ r ≠ i ∧ r ≠ j := by
  apply Classical.byContradiction
  intro bad
  have q := bound (xs:=[i,j]) m (by
    intro r h
    by_cases a : r=i
    · simp [a]
    have b : r=j := Classical.byContradiction fun n => bad ⟨r,h,a,n⟩
    simp [b])
  exact (by decide : ¬3 ≤ 2) q

theorem clean {C : I → Prop} (m : Many 3 C) {P Q : A → E → E → Prop}
    {a : A} {e : E} (keep : ∀ u v, P a u v → Q a u v)
    (old : ∀ u v, Q a u v → u ≠ e → v ≠ e → P a u v)
    (i : I) (mark : E → I)
    (replace : ∀ u v, Q a u v → ∀ r, C r → r ≠ i →
      (u ≠ e → r ≠ mark u) → (v ≠ e → r ≠ mark v) → has P a) :
    has Q a ↔ has P a := by
  refine ⟨?_,fun ⟨u,v,h⟩ => ⟨u,v,keep _ _ h⟩⟩
  rintro ⟨u,v,h⟩
  by_cases l : u=e
  · obtain ⟨r,p,d,n⟩ := spare m i (mark v)
    exact replace _ _ h r p d (fun g => (g l).elim) (fun _ => n)
  by_cases b : v=e
  · obtain ⟨r,p,d,n⟩ := spare m i (mark u)
    exact replace _ _ h r p d (fun _ => n) (fun g => (g b).elim)
  exact ⟨u,v,old u v h l b⟩

theorem pullback {P Q : A → E → E → Prop} (f : A → A) (valid : A → Prop)
    (image : ∀ a, valid a → valid (f a) ∧ f (f a) = f a)
    (fixed : ∀ a, valid a → f a = a → (has Q a ↔ has P a))
    (symm : ∀ a, valid a → (has Q a ↔ has Q (f a))) (a : A) (h : valid a) :
    has Q a ↔ has P (f a) :=
  (symm a h).trans (fixed _ (image a h).1 (image a h).2)

end StarHistory
