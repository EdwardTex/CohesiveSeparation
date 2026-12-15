import ColorSwap

namespace ColorLayer
open DeltaFamily ColorCount Mass
open scoped Classical
variable {V I J : Type} {P : Family V} {E X F : SetOf V}
  {M : Model V I J} {L : List (SetOf V)} {q : Nat} {x y z w : V} {i j : I}

/-- Give each marked vertex a resource that cannot serve another one. -/
theorem pack {T : Type} {D : List V} (nd : D.Nodup) {A : SetOf V} {B : SetOf T}
    {R : List T} (f : V → T → Prop)
    (get : ∀ x, A x → ∃ t ∈ R, B t ∧ f x t)
    (uniq : ∀ x y t, A x → A y → f x t → f y t → x = y) : num D A ≤ num R B := by
  have h := massCover D (MoonBound.inside R B) A (fun t x => f x t)
    (fun x _ a => by
      obtain ⟨t,m,b,r⟩ := get x a
      exact ⟨t,Mass.mem.mpr ⟨m,b⟩,r⟩) (k:=1) (by
        intro t _
        by_cases e : ∃ x, A x ∧ f x t
        · obtain ⟨x,p,h⟩ := e
          exact Mass.solo nd (fun y _ a => uniq y x t a.1 p a.2 h)
        · have r : MoonBound.inside D (fun x => A x ∧ f x t) = [] :=
            List.eq_nil_iff_forall_not_mem.mpr (fun x m => e ⟨x,(Mass.mem.mp m).2⟩)
          unfold num
          rw [r]
          exact Nat.zero_le _)
  rw [Nat.mul_one] at h
  exact h

theorem single.unique (h : single X x F) (g : single X y F) (m : X x) : x = y :=
  Classical.byContradiction fun n => h.1 (g.2 x ⟨m,n⟩)

def offers (M : Model V I J) (E X : SetOf V) (i : I) (F : SetOf V) :=
  ∃ x, slot M E X i x ∧ single X x F

theorem offerCount (a : Layout M P E L q) (b : Least M P E L X)
    (u : used M P X z) (n : ¬X z)
    (g : ∀ y, slot M E X (M.c z) y → ∃ F ∈ L, single X y F) :
    q ≤ num L (offers M E X (M.c z)) := by
  apply Nat.le_trans (slots a b u n)
  apply pack a.d.nd (single X)
  · intro y s
    obtain ⟨F,m,r⟩ := g y s
    exact ⟨F,m,⟨y,s,r⟩,r⟩
  exact fun _ _ _ s _ p t => p.unique t s.1.1

theorem varyingCount (a : Layout M P E L q) (b : Least M P E L X)
    (v : varies M P L X w) : q ≤ num L (offers M E X (M.c w)) :=
  offerCount a b v.1 v.outside (fun _ s => by
    obtain ⟨F,m,r,_⟩ := expose a b v s
    exact ⟨F,m,r⟩)

theorem twoColors (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) {A B : SetOf (SetOf V)}
    (l : q ≤ num L A) (r : q ≤ num L B)
    (out : ∀ F ∈ L, A F ∨ B F → ¬sub X F) :
    ∃ F ∈ L, A F ∧ B F := by
  apply Classical.byContradiction
  intro no
  have h : num L A + num L B ≤ num L (fun F => A F ∨ B F) :=
    Mass.disj L (fun F m u v => no ⟨F,m,u,v⟩) (fun _ _ => Or.inl) (fun _ _ => Or.inr)
  have g : num L (sub X) + num L (fun F => A F ∨ B F) ≤ num L (fun _ => True) :=
    Mass.disj L (fun F m t u => out F m u t) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have := twoThrough a b
  rw [fullMass _ (fun _ _ => trivial)] at g
  omega

theorem vacant (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) (v : varies M P L X w)
    (u : used M P X z) (n : ¬X z) (ne : M.c z ≠ M.c w) :
    ∃ x, slot M E X (M.c z) x ∧ ∀ F ∈ L, ¬single X x F := by
  apply Classical.byContradiction
  intro no
  have t := offerCount a b u n (fun y p => Classical.byContradiction fun m =>
    no ⟨y,p,fun F l s => m ⟨F,l,s⟩⟩)
  obtain ⟨F,_,⟨x,s,h⟩,y,r,g⟩ := twoColors a b small t (varyingCount a b v) (by
    rintro F _ (⟨x,s,h⟩|⟨x,s,h⟩) f <;> exact h.1 (f x s.1.1))
  exact ne (s.2.symm.trans ((congrArg M.c (h.unique g s.1.1)).trans r.2))

/-- A minimizing exchange cannot change the varying color under this budget.
    Even the two swapped slots have the same color. -/
theorem stableColor (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) (v : varies M P L X w)
    (s : slot M E X (M.c z) x) (u : used M P X z) (n : ¬X z)
    (none : ∀ F ∈ L, single X x F → ¬F z) :
    ∃ t, varies M P L (swapAt X x z) t ∧ M.c t = M.c w := by
  obtain ⟨c,h⟩ := exchange a b s u n none
  obtain ⟨t,r⟩ := variation a c
  refine ⟨t,r,?_⟩
  obtain ⟨F,_,⟨i,p,f⟩,j,g,k⟩ := twoColors a b small (varyingCount a b v)
      (varyingCount a c r) (by
        rintro F m (⟨y,l,j⟩|⟨y,l,j⟩) e
        · exact j.1 (e _ l.1.1)
        apply j.1
        rcases l.1.1 with d|d
        · exact e _ d.1
        exact d.symm ▸ h F m e)
  have eq : M.c i = M.c j := by
    by_cases l : i = j
    · exact congrArg M.c l
    have e : i = x := Classical.byContradiction fun m =>
      f.1 (k.2 i ⟨.inl ⟨p.1.1,m⟩,l⟩)
    have d : j = z := g.1.1.resolve_left (fun m => k.1 (f.2 j ⟨m.1,Ne.symm l⟩))
    rw [e,d,s.2]
  exact g.2.symm.trans (eq.symm.trans p.2)

theorem position {D : List V} (u : x ∈ D) (v : y ∈ D)
    (e : D.idxOf x = D.idxOf y) : x = y := by
  induction D with
  | nil => simp at u
  | cons t ts ih =>
    by_cases h : t = x
    · subst t
      by_cases l : x = y
      · exact l
      have o : (x == y) = false := by simp [beq_eq_false_iff_ne.mpr l]
      simp [List.idxOf_cons,o] at e
    by_cases l : t = y
    · subst t
      have o : (y == x) = false := beq_eq_false_iff_ne.mpr h
      simp [List.idxOf_cons,o] at e
    apply ih ((List.mem_cons.mp u).resolve_left (Ne.symm h))
      ((List.mem_cons.mp v).resolve_left (Ne.symm l))
    simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr l] using e

/-- A facet pays for the last slot it omits in one color. -/
def pays (M : Model V I J) (E X : SetOf V) (i : I) (y : V) (F : SetOf V) :=
  ¬F y ∧ ∀ x, slot M E X i x → ¬F x → M.D.idxOf x ≤ M.D.idxOf y

theorem single.paysFor (m : single X y F) : pays M E X i y F := by
  refine ⟨m.1,fun x s n => ?_⟩
  have e : x = y := Classical.byContradiction fun h => n (m.2 _ ⟨s.1.1,h⟩)
  simp [e]

theorem pays.unique (d : FaceCount.Ground M.D) (s : slot M E X i x)
    (r : slot M E X i y) (p : pays M E X i x F) (t : pays M E X i y F) : x = y :=
  position (d.all _) (d.all _) (Nat.le_antisymm (t.2 x s p.1) (p.2 y r t.1))

def thin (M : Model V I J) (E X : SetOf V) (i : I) (L : List (SetOf V)) (y : V) :=
  ∀ F ∈ L, ∀ G ∈ L, pays M E X i y F → pays M E X i y G → F = G

/-- If x is earlier than y or has another color, a facet obtained by
    omitting y from the exchanged object is charged to y. -/
theorem second (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) (v : varies M P L X w)
    (s : slot M E X (M.c z) x) (u : used M P X z) (n : ¬X z)
    (none : ∀ F ∈ L, single X x F → ¬F z)
    (r : slot M E X (M.c w) y) (diff : x ≠ y)
    (order : M.c z = M.c w → M.D.idxOf x ≤ M.D.idxOf y) :
    ∃ F ∈ L, pays M E X (M.c w) y F ∧ F z := by
  obtain ⟨c,_⟩ := exchange a b s u n none
  obtain ⟨t,p,e⟩ := stableColor a b small v s u n none
  have g : slot M E (swapAt X x z) (M.c t) y :=
    ⟨⟨.inl ⟨r.1.1,Ne.symm diff⟩,r.1.2⟩,r.2.trans e.symm⟩
  obtain ⟨F,m,k,_⟩ := expose a c p g
  have h : z ≠ y := fun f => n (f.symm ▸ r.1.1)
  refine ⟨F,m,⟨k.1,?_⟩,k.2 _ ⟨.inr rfl,h⟩⟩
  intro l sl no
  by_cases d : l = y
  · simp [d]
  have j : l = x := Classical.byContradiction fun o => no (k.2 _ ⟨.inl ⟨sl.1.1,o⟩,d⟩)
  subst l
  exact order (s.2.symm.trans sl.2)
end ColorLayer
