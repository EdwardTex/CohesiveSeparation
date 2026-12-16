import Std

namespace CoverProbe

-- Delete the new record e and the queried old record p. On a strict
-- connection all remaining membership conditions factor through this
-- projection. Free alternatives are counted among the guards.
variable {E : Type} {p e : E} {X Y : E → Prop}
def outside (p e : E) (Z : E → Prop) : E → Prop := fun a => a ≠ p ∧ a ≠ e ∧ Z a

structure Instance (p e : E) where
  different : p ≠ e
  ok : (E → Prop) → Prop
  read : (E → Prop) → Prop

variable (D : Instance p e)

def valid (edit : Prop) (Z : E → Prop) :=
  D.ok (outside p e Z) ∧ (Z e → edit) ∧ (Z p → Z e ∨ D.read (outside p e Z))

structure Greatest (edit : Prop) (Z : E → Prop) : Prop where
  fair : valid D edit Z
  top : ∀ W, valid D edit W → ∀ a, W a → Z a

variable {D}

theorem copy {u v : Prop} (a : Greatest D u X) (b : Greatest D v Y) :
    ∀ t, outside p e X t → outside p e Y t := by
  have ok : valid D v (outside p e X) := by
    have w : outside p e (outside p e X) = outside p e X := by
      funext z
      apply propext
      exact ⟨fun f => f.2.2, fun f => ⟨f.1,f.2.1,f⟩⟩
    exact ⟨w.symm ▸ a.fair.1,fun f => (f.2.1 rfl).elim,fun f => (f.1 rfl).elim⟩
  intro t h
  exact ⟨h.1,h.2.1,b.top _ ok t h⟩

theorem readout {u : Prop} (a : Greatest D u X) :
    X p ↔ u ∨ D.read (outside p e X) := by
  constructor
  · exact fun h => (a.fair.2.2 h).imp a.fair.2.1 id
  intro q
  let W := fun t => X t ∨ t = p ∨ t = e ∧ u
  have w : outside p e W = outside p e X := by
    funext t
    apply propext
    refine ⟨?_,fun h => ⟨h.1,h.2.1,.inl h.2.2⟩⟩
    rintro ⟨n,m,s|s|s⟩
    · exact ⟨n,m,s⟩
    · exact (n s).elim
    exact (m s.1).elim
  have ok : valid D u W := by
    unfold valid
    rw [w]
    refine ⟨a.fair.1,?_,fun _ => q.imp (fun s => Or.inr (Or.inr ⟨rfl,s⟩)) id⟩
    rintro (h|h|h)
    · exact a.fair.2.1 h
    · exact (D.different h.symm).elim
    exact h.2
  exact a.top _ ok p (.inr (.inl rfl))

theorem single (a : Greatest D False X) (b : Greatest D True Y) (t : E) :
    (t ≠ e ∧ Y t ∧ ¬ X t) ↔ t = p ∧ ¬ D.read (outside p e X) := by
  constructor
  · rintro ⟨n,l,f⟩
    have eq : t = p := Classical.byContradiction fun m => f (copy b a t ⟨m,n,l⟩).2.2
    subst t
    exact ⟨rfl,fun r => f ((readout a).mpr (.inr r))⟩
  rintro ⟨rfl,f⟩
  exact ⟨D.different,(readout b).mpr (.inl trivial), fun l =>
    f (((readout a).mp l).resolve_left id)⟩

end CoverProbe
