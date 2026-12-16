import Std

namespace BatchSlots
variable {I X S : Type}

-- The query list can depend on the hidden row only through replies.
def sound (obs : I → X → Bool) (pay : X → Prop) (path : X → List I) :=
  ∀ x y, (∀ i ∈ path x, obs i x = obs i y) → (pay x ↔ pay y)

theorem twin {obs : I → X → Bool} {pay : X → Prop} {path : X → List I}
    (ok : sound obs pay path) (active : I → S → Prop) (x : X)
    (h : pay x) (diff : ∀ s, ∃ y, ¬pay y ∧ ∀ i, ¬active i s → obs i x = obs i y) :
    ∀ s, ∃ i ∈ path x, active i s := by
  intro s
  obtain ⟨y,n,e⟩ := diff s
  apply Classical.byContradiction
  intro b
  exact n ((ok x y (fun i m => e i (fun a => b ⟨i,m,a⟩))).mp h)

-- Erasing a witness for each distinct slot exhausts a tight budget.
theorem tight [DecidableEq S] {slots path : List S}
    (nd : slots.Nodup) (cap : path.length ≤ slots.length)
    (hit : ∀ s ∈ slots, s ∈ path) : path.Perm slots := by
  induction slots generalizing path with
  | nil =>
    simp at cap
    simp [cap]
  | cons s tail ih =>
    obtain ⟨ns,nt⟩ := List.nodup_cons.mp nd
    have m := hit s (by simp)
    have len := List.length_erase_of_mem m
    simp only [List.length_cons] at cap
    apply (List.perm_cons_erase m).trans
    apply List.Perm.cons
    apply ih nt (by omega)
    intro t e
    have ne : t ≠ s := fun h => ns (h ▸ e)
    exact (List.mem_erase_of_ne ne).mpr (hit t (by simp [e]))

-- For the two data rows, a choice mismatch toggles the answer.
def reply (y x q tag : Bool) := y ^^ (tag && (x ^^ q))

theorem matchBit (y x q : Bool) :
    reply y x q true = reply y x q false ↔ x = q := by
  cases y <;> cases x <;> cases q <;> decide

theorem sameData (y x q : S → Bool) :
    (∀ i, reply (y i) (x i) (q i) true = reply (y i) (x i) (q i) false) ↔ x = q := by
  simp only [matchBit,funext_iff]

end BatchSlots
