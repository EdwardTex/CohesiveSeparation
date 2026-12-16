import LinkCopy

namespace LinkRows
open LinkCopy
variable {V : Type} {F G H : Shadow V} {ρ f : V → V} {x r a b : V}

def closed (G : Shadow V) (a i : V) := i=a ∨ G.edge a i
def uniqueAt (ρ : V → V) (a : V) := ∀ i, ρ i = a ↔ i = a
def rigid (G : Shadow V) (ρ : V → V) :=
  ∀ a b, a ≠ b → closed G a = closed G b → uniqueAt ρ a

def second (G : Shadow V) (x r : V) :=
  ∃ s, s ≠ x ∧ s ≠ r ∧ (G.mem r → G.mem s) ∧ ∀ i, G.edge r i → G.edge s i

theorem adjacent (n : a ≠ b) (h : closed G a = closed G b) : G.edge a b := by
  have p : closed G a b := by rw [h]; exact .inl rfl
  exact p.resolve_left n.symm

theorem force (h : closed G a = closed G b) {c : V}
    (w : G.edge c b) (d : ¬G.edge a c) : c=a := by
  have p : closed G a c := by rw [h]; exact .inr (G.sym _ _ w)
  exact p.resolve_right d

theorem single (d : dominates G b a) {z : V} (h : closed G a = closed G z) :
    a=z := by
  apply Classical.byContradiction
  intro n
  exact d.1 (force h (d.2 _ (adjacent n h)) (incompatible d))

theorem first (G : Shadow V) : rigid G id :=
  fun _ _ _ _ _ => Iff.rfl

theorem advance (p : Pull F G ρ) (e : Edit G H f x r)
    (t : second H x r) (l : rigid F ρ) : rigid F (ρ ∘ f) := by
  intro a b n h i
  have u := l a b n h
  have v := l b a n.symm h.symm
  have ab : G.edge a b := (p.edge _ _).mpr (by
    rw [(u a).mpr rfl,(v b).mpr rfl]
    exact adjacent n h)
  have post := compose p e
  have neq : x ≠ a := by
    rintro rfl
    have ax := (post.edge r b).mp ((copied e).2 b (e.keep _ _ ab))
    have nb : b ≠ x := n.symm
    simp only [Function.comp_apply,e.rest _ nb,(v b).mpr rfl,e.rest _ e.diff] at ax
    have diff : ¬F.edge x (ρ r) := by
      intro z
      have g : G.edge x r := (p.edge _ _).mpr (by rw [(u x).mpr rfl]; exact z)
      exact incompatible (copied e) (e.keep _ _ g)
    exact e.diff ((u _).mp (force h ax diff))
  have nr : r ≠ a := by
    rintro rfl
    obtain ⟨s,d,k,_,w⟩ := t
    have sb := (p.edge s b).mp (by
      have z := (e.edge s b).mp (w b (e.keep _ _ ab))
      have nb : b ≠ x := by
        intro g
        have q := (e.edge _ _).mp (e.keep _ _ ab)
        rw [e.rest _ e.diff,g,e.shift] at q
        exact G.strict _ q
      rw [e.rest _ d,e.rest _ nb] at z
      exact z)
    rw [(v b).mpr rfl] at sb
    have diff : ¬F.edge r (ρ s) := by
      intro z
      have g : G.edge r s := (p.edge _ _).mpr (by rw [(u r).mpr rfl]; exact z)
      exact H.strict _ (w s (e.keep _ _ g))
    exact k ((u _).mp (force h sb diff))
  by_cases eq : i=x
  · subst i
    simp only [Function.comp_apply,e.shift,u r,nr,neq]
  simp only [Function.comp_apply,e.rest _ eq,u i]

end LinkRows
