import Std
namespace Pivot
variable {V : Type}
abbrev Graph (V : Type) := V → V → Prop
structure Simple (G : Graph V) : Prop where
  sym : ∀ x y, G x y → G y x
  loop : ∀ x, ¬G x x

def MIS (G : Graph V) (U S : V → Prop) :=
  (∀ x, S x → U x) ∧ (∀ x y, S x → S y → ¬G x y) ∧
  (∀ x, U x → S x ∨ ∃ y, S y ∧ G x y)
def Away (G : Graph V) (U : V → Prop) (w x : V) :=
  U x ∧ x ≠ w ∧ ¬G w x
def drop (w : V) (S : V → Prop) (x : V) := S x ∧ x ≠ w

theorem remove {G : Graph V} {U S : V → Prop} {w : V}
    (s : Simple G) (sw : S w) (m : MIS G U S) :
    MIS G (Away G U w) (drop w S) := by
  obtain ⟨a,b,c⟩ := m
  refine ⟨fun x h => ⟨a x h.1,h.2,b w x sw h.1⟩,
          fun x y hx hy => b x y hx.1 hy.1,?_⟩
  intro x h
  rcases c x h.1 with k|⟨y,hy,e⟩
  · exact .inl ⟨k,h.2.1⟩
  · refine .inr ⟨y,⟨hy,?_⟩,e⟩
    rintro rfl
    exact h.2.2 (s.sym _ _ e)

theorem restore {G : Graph V} {U S : V → Prop} {w : V}
    (s : Simple G) (uw : U w) (sw : S w)
    (m : MIS G (Away G U w) (drop w S)) : MIS G U S := by
  obtain ⟨a,b,c⟩ := m
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases h : x = w
    · exact h.symm ▸ uw
    · exact (a x ⟨hx,h⟩).1
  · intro x y hx hy e
    by_cases h : x = w
    · subst x
      exact (a y ⟨hy,fun k => s.loop w (k ▸ e)⟩).2.2 e
    by_cases k : y = w
    · subst y
      exact (a x ⟨hx,h⟩).2.2 (s.sym _ _ e)
    exact b x y ⟨hx,h⟩ ⟨hy,k⟩ e
  · intro x hx
    by_cases h : x = w
    · exact .inl (h.symm ▸ sw)
    by_cases e : G w x
    · exact .inr ⟨w,sw,s.sym _ _ e⟩
    rcases c x ⟨hx,h,e⟩ with k|⟨y,hy,f⟩
    · exact .inl k.1
    · exact .inr ⟨y,hy.1,f⟩

def Changed (G H : Graph V) (U S : V → Prop) := ¬ (MIS G U S ↔ MIS H U S)
def Near (G : Graph V) (v w : V) := v = w ∨ G v w

theorem pivot {G H : Graph V} {U S : V → Prop} {v : V}
    (g : Simple G) (h : Simple H) (uv : U v)
    (fix : ∀ w, Near G v w → ∀ x, G w x ↔ H w x)
    (d : Changed G H U S) :
    ∃ w, Near G v w ∧ S w ∧ Changed G H (Away G U w) (drop w S) := by
  have has : MIS G U S ∨ MIS H U S := by
    by_cases a : MIS G U S
    · exact .inl a
    · exact .inr (Classical.byContradiction fun b =>
        d ⟨fun x => (a x).elim,fun x => (b x).elim⟩)
  have hit : ∃ w, Near G v w ∧ S w := by
    rcases has with a|a
    · rcases a.2.2 v uv with k|⟨y,hy,e⟩
      · exact ⟨v,.inl rfl,k⟩
      · exact ⟨y,.inr e,hy⟩
    · rcases a.2.2 v uv with k|⟨y,hy,e⟩
      · exact ⟨v,.inl rfl,k⟩
      · exact ⟨y,.inr ((fix v (.inl rfl) y).mpr e),hy⟩
  obtain ⟨w,n,sw⟩ := hit
  have uw : U w := has.elim (fun a => a.1 w sw) (fun a => a.1 w sw)
  have eq : Away G U w = Away H U w := by
    funext x
    simp only [Away,fix w n x]
  refine ⟨w,n,sw,?_⟩
  intro same
  apply d
  constructor
  · intro a
    have r := same.mp (remove g sw a)
    rw [eq] at r
    exact restore h uw sw r
  · intro a
    have r := remove h sw a
    rw [← eq] at r
    exact restore g uw sw (same.mpr r)

theorem injective {w : V} {S T : V → Prop} (a : S w) (b : T w)
    (e : drop w S = drop w T) : S = T := by
  funext x
  by_cases h : x = w
  · subst x; simp [a,b]
  · have := congrFun e x
    simpa [drop,h] using this

#print axioms pivot
#print axioms injective
end Pivot
