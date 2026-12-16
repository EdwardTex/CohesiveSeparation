import PeerMatrix

namespace QuotaGate
open PeerMatrix

variable {I J : Type} {k : Nat} {M : I → J → Prop} {R : I → Prop} {C : J → Prop}

-- The root requests a selected row, rows request incident columns,
-- and selected columns request the root.
structure Witness (M : I → J → Prop) (k : Nat) (R : I → Prop) (C : J → Prop) where
  root : Prop
  row : I → Prop
  col : J → Prop
  enter : root → ∃ i, full k (R i) ∧ row i
  follow : ∀ i, row i → ∃ j, M i j ∧ col j
  close : ∀ j, col j → full k (C j) ∧ root

def active (w : Witness M k R C) := w.root ∨ (∃ i, w.row i) ∨ (∃ j, w.col j)

theorem returns {w : Witness M k R C} (h : active w) : w.root := by
  rcases h with r|⟨i,p⟩|⟨j,p⟩
  · exact r
  · obtain ⟨j,_,c⟩ := w.follow i p
    exact (w.close j c).2
  exact (w.close j p).2

theorem force {w : Witness M k R C} (h : active w) :
    ∃ i j, M i j ∧ R i ∧ C j := by
  obtain ⟨i,p,a⟩ := w.enter (returns h)
  obtain ⟨j,m,b⟩ := w.follow i a
  exact ⟨i,j,m,(switch _).mp p,(switch _).mp (w.close j b).1⟩

theorem build (h : ∃ i j, M i j ∧ R i ∧ C j) :
    ∃ w : Witness M k R C, w.root := by
  obtain ⟨i,j,m,a,b⟩ := h
  refine ⟨⟨True,fun x => x = i,fun y => y = j,
    fun _ => ⟨i,(switch _).mpr a,rfl⟩,?_,?_⟩,trivial⟩
  · rintro x rfl
    exact ⟨j,m,rfl⟩
  · rintro y rfl
    exact ⟨(switch _).mpr b,trivial⟩

theorem anyGate : (∃ w : Witness M k R C, active w) ↔
    (∃ i j, M i j ∧ R i ∧ C j) := by
  constructor
  · rintro ⟨w,h⟩
    exact force h
  intro h
  obtain ⟨w,g⟩ := build (k:=k) h
  exact ⟨w,.inl g⟩

-- The membership reduction has no feedback. Query a column after a
-- sequence of row activations. It can be a different column each time.
theorem lookup {d : Nat} (j : J) :
    collect d (fun i => M i j ∧ full k (R i)) ↔ ∃ i, M i j ∧ R i := by
  simp only [someChild,switch]

end QuotaGate
