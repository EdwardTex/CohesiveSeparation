import Std

namespace ProbeFaces

variable {V P : Type} (G : V → V → Prop) (pad : V → P → Prop)

structure Frame : Prop where
  symm : ∀ u v, G u v → G v u
  ir : ∀ u, ¬G u u
  free : ∀ u v w, G u v → G u w → G v w → False
  mate : ∀ x, ∃ y, G x y ∧ ∀ p, pad x p → pad y p
  missing : ∀ x, ∃ p, ¬pad x p

-- The padding vertices form a clique. An extra apex, when present,
-- belongs to a separate branch and sees no padding.
def complete (A : V → Prop) (B : P → Prop) :=
  (∀ x y, A x → A y → x ≠ y → G x y) ∧
  (∀ x p, A x → B p → pad x p)

def maximal (A : V → Prop) (B : P → Prop) :=
  complete G pad A B ∧
  (∀ z, (∀ x, A x → z ≠ x → G z x) → (∀ p, B p → pad z p) → A z) ∧
  (∀ p, (∀ x, A x → pad x p) → B p)

def pair (x y z : V) := z = x ∨ z = y
def shared (x y : V) (p : P) := pad x p ∧ pad y p

theorem classify (s : Frame G pad) (A : V → Prop) (B : P → Prop) :
    maximal G pad A B ↔
    (A = (fun _ => False) ∧ B = fun _ => True) ∨
    ∃ x y, G x y ∧ A = pair x y ∧ B = shared pad x y := by
  constructor
  · rintro ⟨⟨c,k⟩,m,n⟩
    by_cases h : ∃ x, A x
    · obtain ⟨x,a⟩ := h
      have e : ∃ y, A y ∧ y ≠ x := by
        obtain ⟨y,xy,w⟩ := s.mate x
        apply Classical.byContradiction
        intro no
        have b : A y := by
          apply m
          · intro z d _
            have zx : z = x := Classical.byContradiction fun l => no ⟨z,d,l⟩
            exact zx.symm ▸ s.symm x y xy
          · exact fun p f => w p (k _ _ a f)
        exact no ⟨y,b,fun r => s.ir x (r ▸ xy)⟩
      obtain ⟨y,b,ne⟩ := e
      have xy := c x y a b (Ne.symm ne)
      have eq : A = pair x y := by
        funext z
        apply propext
        constructor
        · intro d
          by_cases u : z = x
          · exact .inl u
          by_cases v : z = y
          · exact .inr v
          exact (s.free x y z xy (c _ _ a d (Ne.symm u)) (c _ _ b d (Ne.symm v))).elim
        rintro (rfl|rfl) <;> assumption
      refine .inr ⟨x,y,xy,eq,?_⟩
      funext p
      apply propext
      refine ⟨fun t => ⟨k _ _ a t,k _ _ b t⟩,fun t => n p ?_⟩
      rw [eq]
      rintro z (rfl|rfl)
      · exact t.1
      · exact t.2
    · have eq : ∀ x, ¬A x := fun x a => h ⟨x,a⟩
      exact .inl ⟨funext fun x => propext (iff_false_intro (eq x)),
        funext fun p => propext (iff_true_intro (n p fun x a => (eq x a).elim))⟩
  rintro (⟨rfl,rfl⟩|⟨x,y,e,rfl,rfl⟩)
  · refine ⟨⟨by simp,by simp⟩,?_,by simp⟩
    intro z _ h
    obtain ⟨p,t⟩ := s.missing z
    exact t (h p trivial)
  · constructor
    · constructor
      · rintro u v (rfl|rfl) (rfl|rfl) ne
        · exact (ne rfl).elim
        · exact e
        · exact s.symm _ _ e
        · exact (ne rfl).elim
      · rintro v p (rfl|rfl) h
        · exact h.1
        · exact h.2
    constructor
    · intro z h _
      by_cases a : z = x
      · exact .inl a
      by_cases b : z = y
      · exact .inr b
      exact (s.free z x y (h _ (.inl rfl) a) (h _ (.inr rfl) b) e).elim
    · exact fun p h => ⟨h x (.inl rfl),h y (.inr rfl)⟩

theorem preserve {H : V → V → Prop} (s : Frame G pad) (t : Frame H pad)
    (incl : ∀ x y, G x y → H x y) {A B} (c : maximal G pad A B) :
    maximal H pad A B := by
  rw [classify H pad t]
  rcases (classify G pad s A B).mp c with h|⟨x,y,g,u,v⟩
  · exact .inl h
  · exact .inr ⟨x,y,incl x y g,u,v⟩

theorem birth {H : V → V → Prop} (t : Frame H pad)
    (x y : V) (edge : H x y) (absent : ¬G x y) :
    maximal H pad (pair x y) (shared pad x y) ∧
    ¬maximal G pad (pair x y) (shared pad x y) := by
  refine ⟨(classify H pad t _ _).mpr (.inr ⟨x,y,edge,rfl,rfl⟩),?_⟩
  intro g
  exact absent (g.1.1 x y (.inl rfl) (.inr rfl) (fun e => t.ir y (e ▸ edge)))

end ProbeFaces
