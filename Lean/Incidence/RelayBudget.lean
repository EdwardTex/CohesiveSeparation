import BlendUnit

namespace RelayBudget
open BlendScale BlendUnit
variable {V : Type} {e f g : Edge V}

noncomputable def holes (D : List V) (e : Edge V) : Nat := by
  classical
  exact (D.filter (fun x => decide (¬e x))).length

open Classical

theorem step (x : V) (D : List V) (e : Edge V) :
    holes (x :: D) e = holes D e + (if e x then 0 else 1) := by
  classical
  by_cases h : e x <;> simp [holes,List.filter_cons,h]

theorem cover (D : List V) (h : tri e f g) :
    D.length ≤ holes D e + holes D f + holes D g := by
  classical
  induction D with
  | nil => simp
  | cons x xs ih =>
    have n := h.2.2.2
    rw [List.length_cons,step,step,step]
    by_cases a : e x <;> by_cases b : f x <;> by_cases c : g x
    all_goals first | exact False.elim (n ⟨x,a,b,c⟩) | (simp [a,b,c]; omega)

theorem six (B : List V) (n : B.length ≥ 7)
    (x : holes B e ≤ 2) (y : holes B f ≤ 2) (z : holes B g ≤ 2) :
    ¬tri e f g := by
  intro h
  have := cover B h
  omega

theorem traces (H : List V) (sub : ∀ x, x ∈ H → e x)
    (h : tri e f g) : H.length ≤ holes H f + holes H g := by
  classical
  have z : holes H e = 0 := by
    simp [holes, List.filter_eq_nil_iff]
    exact sub
  have := cover H h
  omega

theorem zone (D H : List V) (n : D.length ≥ 6) (m : H.length = 3)
    (sub : ∀ x, x ∈ H → e x) (x : holes D e ≤ 2)
    (y : holes D f + holes H f ≤ 3)
    (z : holes D g + holes H g ≤ 3) : ¬tri e f g := by
  intro h
  have := cover D h
  have := traces H sub h
  omega

theorem bare (H : List V) (m : H.length = 3)
    (sub : ∀ x, x ∈ H → e x) (y : holes H f ≤ 1)
    (z : holes H g ≤ 1) : ¬tri e f g := by
  intro h
  have := traces H sub h
  omega

-- A shared omission in a six-point ground set costs a seventh hole.
theorem overlap (B : List V) (x : V) (m : x ∈ B) (a : ¬e x)
    (b : ¬f x) (h : tri e f g) :
    B.length + 1 ≤ holes B e + holes B f + holes B g := by
  classical
  induction B with
  | nil => simp at m
  | cons i xs ih =>
    rw [List.length_cons,step,step,step]
    rcases List.mem_cons.mp m with rfl | old
    · have := cover xs h
      simp [a,b]
      omega
    · have := ih old
      have n := h.2.2.2
      by_cases u : e i <;> by_cases v : f i <;> by_cases w : g i
      all_goals first | exact False.elim (n ⟨i,u,v,w⟩) | (simp [u,v,w]; omega)

theorem five (B : List V) (m : B.length = 6) (x t : V)
    (mem : x ∈ B) (miss : ¬e x) (tag : e t)
    (a : holes B e ≤ 2) (b : holes B f ≤ 2) (c : holes B g ≤ 2)
    (u : holes B f = 2 → f x → f t) (v : holes B g = 2 → g x → g t) :
    ¬tri e f g := by
  intro h
  have := cover B h
  by_cases i : f x
  · by_cases j : g x
    · exact h.2.2.2 ⟨t,tag,u (by omega) i,v (by omega) j⟩
    · have := overlap B x mem miss j (flip h)
      omega
  · have := overlap B x mem miss i h
    omega

end RelayBudget
