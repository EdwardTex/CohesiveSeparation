import QuietFlow
import BlendUnit

namespace QuietHit
open BlendUnit
variable {V : Type} {A : SetE V} {E root : Edge V}

def promoted (A : SetE V) (E e : Edge V) :=
  A e ∧ ¬kept A e ∧ kept (BlendUnit.insert A E) e

theorem usesEdit {e : Edge V} (h : promoted A E e) :
    kept (BlendUnit.insert A E) E := by
  obtain ⟨_,old,S,sub,v,m⟩ := h
  by_cases b : S E
  · exact ⟨S,sub,v,b⟩
  exact False.elim (old ⟨S,fun f a =>
    (sub f a).resolve_right (fun eq => b (eq ▸ a)),v,m⟩)

-- If every newly surviving record reaches a previously dead root,
-- all three observables agree on this step.
theorem first {output : Prop} (new : ¬A E)
    (old : A root) (dead : ¬kept A root)
    (sound : ∀ e, kept (BlendUnit.insert A E) e → ¬kept A e → output)
    (realize : output → kept (BlendUnit.insert A E) root) :
    (promoted A E root ↔ output) ∧
    ((∃ e, promoted A E e) ↔ output) ∧
    (kept (BlendUnit.insert A E) E ↔ output) := by
  have one : promoted A E root ↔ output :=
    ⟨fun h => sound _ h.2.2 dead,fun o => ⟨old,dead,realize o⟩⟩
  exact ⟨one,⟨fun ⟨e,h⟩ => sound e h.2.2 h.2.1,
    fun o => ⟨root,one.mpr o⟩⟩,
    ⟨fun k => sound E k (fun ⟨_,s,_,u⟩ => new (s E u)),
    fun o => usesEdit (one.mpr o)⟩⟩

theorem gap {n : Nat} {output : Prop} (copy : Fin n → Edge V)
    (distinct : ∀ i j, copy i = copy j → i = j)
    (fixed : ∀ i, A (copy i) ∧ ¬kept A (copy i))
    (sound : ∀ e, kept (BlendUnit.insert A E) e → ¬kept A e → output)
    (loud : output → ∀ i, kept (BlendUnit.insert A E) (copy i)) :
    (¬output ∧ ∀ e, ¬promoted A E e) ∨
    (output ∧ ∃ f : Fin n → Edge V, (∀ i j, f i = f j → i = j) ∧
      ∀ i, promoted A E (f i)) := by
  by_cases u : output
  · exact .inr ⟨u,copy,distinct,fun i => ⟨(fixed i).1,(fixed i).2,loud u i⟩⟩
  exact .inl ⟨u,fun e h => u (sound e h.2.2 h.2.1)⟩

end QuietHit
