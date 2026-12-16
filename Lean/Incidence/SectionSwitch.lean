import SectionCell

namespace SectionSwitch
open DeltaFamily SectionCell KnownGap
variable {V : Type} {L : List (SetOf V)}
    {A B C : SetOf V} {x y : V}

-- If every known facet excludes exactly one point, replacing that
-- point by the one excluded in another tuple again escapes every facet.
def transversal (L : List (SetOf V)) (B : SetOf V) :=
  ∀ F ∈ L, ∃ v, B v ∧ ¬F v ∧ ∀ u, B u → ¬F u → u = v

theorem onto {α : Type} (U : List α) (W : List α) (d : U.Nodup)
    (b : U.length = W.length) (s : U ⊆ W) : W ⊆ U := by
  classical
  induction U generalizing W with
  | nil => cases W <;> simp_all
  | cons u U ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp d
    have w : u ∈ W := s (by simp)
    have z : U ⊆ W.erase u := by
      intro a l
      have ne : a ≠ u := fun e => n (e ▸ l)
      exact (List.mem_erase_of_ne ne).mpr (s (by simp [l]))
    have q := ih (W.erase u) m (by rw [List.length_erase_of_mem w,←b]; simp) z
    intro a p
    by_cases e : a = u
    · simp [e]
    exact List.mem_cons_of_mem _ (q ((List.mem_erase_of_ne e).mpr p))

-- The number of private rows equals the entire list length, so
-- every row is used and every point has a unique excluding row.
theorem tight (h : minimal L A) (U : List V) (d : U.Nodup)
    (b : U.length = L.length) (all : ∀ x, A x ↔ x ∈ U) :
    transversal L A ∧ (∀ x, A x → ∀ D ∈ L, ∀ F ∈ L, ¬D x → ¬F x → D = F) := by
  classical
  let row := fun x => if a : A x then Classical.choose (privateRow h a) else A
  have prop : ∀ x, A x → row x ∈ L ∧ ¬row x x ∧ ∀ y, A y → y ≠ x → row x y := by
    intro x a
    simpa [row,a] using Classical.choose_spec (privateRow h a)
  have inject : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → row x ≠ row y := by
    intro x m y n e f
    have a := (all x).mpr m
    have r := (all y).mpr n
    exact (prop y r).2.1 (f ▸ (prop x a).2.2 y r (Ne.symm e))
  have dup : (U.map row).Nodup := by
    apply List.pairwise_map.mpr
    clear b all
    induction U with
    | nil => simp
    | cons a U ih =>
      obtain ⟨n,s⟩ := List.nodup_cons.mp d
      exact List.pairwise_cons.mpr ⟨fun y m => inject a (by simp) y (by simp [m])
        (fun e => n (e.symm ▸ m)), ih s (fun x i y j =>
          inject x (by simp [i]) y (by simp [j]))⟩
  have subrows : U.map row ⊆ L := by
    intro F m
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp m
    exact (prop x ((all x).mpr g)).1
  have back := onto _ _ dup (by simpa using b) subrows
  have single : ∀ x, A x → ∀ D ∈ L, ¬D x → D = row x := by
    intro x a D m n
    obtain ⟨y,g,rfl⟩ := List.mem_map.mp (back m)
    have eq : x = y := Classical.byContradiction fun ne =>
      n ((prop y ((all y).mpr g)).2.2 x a ne)
    rw [eq]
  refine ⟨?_,fun x a D i F j u v => (single x a D i u).trans (single x a F j v).symm⟩
  intro D m
  obtain ⟨x,g,rfl⟩ := List.mem_map.mp (back m)
  have a := (all x).mpr g
  exact ⟨x,a,(prop x a).2.1,fun y o n => Classical.byContradiction
    (fun ne => n ((prop x a).2.2 y o ne))⟩


theorem exchange (a : transversal L A) (b : transversal L B)
    (h : minimal L A)
    (once : ∀ D ∈ L, ∀ F ∈ L, ¬D x → ¬F x → D = F) (m : A x) (n : ¬B x) :
    ∃ y, B y ∧ ¬A y ∧ uncovered L (put (drop A x) y) := by
  obtain ⟨D,i,l,g⟩ := privateRow h m
  obtain ⟨y,w,o,_⟩ := b D i
  have e : y ≠ x := fun t => n (t ▸ w)
  refine ⟨y,w,fun u => o (g y u e),?_⟩
  intro F j s
  obtain ⟨v,p,q,_⟩ := a F j
  have r : v = x := Classical.byContradiction fun ne => q (s v (.inl ⟨p,ne⟩))
  subst v
  have DF : D = F := once D i F j l q
  exact o (DF.symm ▸ s y (.inr rfl))

-- A single unseen facet contains both tuples, so the hybrid is
-- feasible. If every escape must be an edit, ridge load one forbids it.
theorem rigid {ed : Family V}
    (a : transversal L A) (b : transversal L B) (h : minimal L A)
    (once : ∀ x, A x → ∀ D ∈ L, ∀ F ∈ L, ¬D x → ¬F x → D = F)
    (ca : sub A C) (cb : sub B C) (ea : ed A)
    (force : ∀ x y, A x → ¬ A y → sub (put (drop A x) y) C →
      uncovered L (put (drop A x) y) → ed (put (drop A x) y))
    (ridge : ∀ x y, ed A → A x → ed (put (drop A x) y) → A y) :
    sub A B := by
  intro x m
  apply Classical.byContradiction
  intro n
  obtain ⟨y,w,o,g⟩ := exchange a b h (once x m) m n
  have c : sub (put (drop A x) y) C := by
    rintro v (s|rfl)
    · exact ca v s.1
    exact cb _ w
  exact o (ridge x y ea m (force x y m o c g))

end SectionSwitch
