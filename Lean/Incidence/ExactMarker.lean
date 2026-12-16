import ExactTree

namespace ExactMarker
open ExactTree
variable {X I : Type} {S : I → X → Prop} {P : X → Prop}

def reads (S : I → X → Prop) (P : X → Prop) (K : I → Prop) :=
  ∀ x y, (∀ i, K i → (S i x ↔ S i y)) → (P x ↔ P y)

theorem decode {K : I → Prop} :
    reads S P K ↔ ∃ f : (I → Prop) → Prop, ∀ x, P x ↔ f (fun i => K i ∧ S i x) := by
  constructor
  · intro r
    refine ⟨fun t => ∃ y, P y ∧ ∀ i, K i → (t i ↔ S i y),fun x => ?_⟩
    constructor
    · exact fun p => ⟨x,p,fun _ k => and_iff_right k⟩
    · rintro ⟨y,p,h⟩
      exact (r x y (fun i k => (and_iff_right k).symm.trans (h i k))).mpr p
  · rintro ⟨f,h⟩ x y e
    rw [h x,h y]
    apply iff_of_eq
    apply congrArg f
    funext i
    exact propext ⟨fun a => ⟨a.1,(e i a.1).mp a.2⟩,fun a => ⟨a.1,(e i a.1).mpr a.2⟩⟩

theorem fixed {K : Sum I Bool → Prop} (u : ∃ x, P x) (v : ∃ x, ¬P x) :
    reads (test S P) Prod.snd K ↔
    K (.inr false) ∧ K (.inr true) ∧ reads S P (fun i => K (.inl i)) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  constructor
  · intro r
    refine ⟨?_,?_,?_⟩
    · apply Classical.byContradiction
      intro n
      refine (r (b,True) (b,False) ?_).mp trivial
      rintro (i|(_|_)) h <;> simp_all [test]
    · apply Classical.byContradiction
      intro n
      refine (r (a,True) (a,False) ?_).mp trivial
      rintro (i|(_|_)) h <;> simp_all [test]
    · intro x y e
      have l : ¬P x ↔ ¬P y := by
        apply r (hard P x) (hard P y)
        rintro (i|(_|_)) h
        · exact e i h
        all_goals simp [test,hard,Classical.em]
      exact ⟨fun p => Classical.byContradiction (fun n => l.mpr n p),
        fun p => Classical.byContradiction (fun n => l.mp n p)⟩
  · rintro ⟨h,k,r⟩ ⟨x,b⟩ ⟨y,c⟩ e
    have m := r x y (fun i p => e (.inl i) p)
    have t : (P x ∨ b) ↔ (P y ∨ c) := e _ h
    have w : (P x ∧ b) ↔ (P y ∧ c) := e _ k
    by_cases z : P y
    · simpa [m,z] using w
    · simpa [m,z] using t

-- Four endpoint transcripts. Along each bit flip both observations are monotone.
theorem two (a b c d e f g h : Bool)
    (s : a ≤ c ∧ b ≤ d ∧ a ≤ e ∧ b ≤ f ∧ c ≤ g ∧ d ≤ h ∧ e ≤ g ∧ f ≤ h)
    (n : (a,b) ≠ (c,d) ∧ (a,b) ≠ (g,h) ∧ (e,f) ≠ (c,d) ∧ (e,f) ≠ (g,h)) :
    (c = true ∧ e = false) ∨ (d = true ∧ f = false) := by
  simp only [Prod.mk.injEq, ne_eq] at n
  have eq : ∀ x y : Bool, (x ≤ y) ↔ (x = true → y = true) := by
    intro x y
    cases x <;> cases y <;> decide
  simp only [eq] at s
  cases c <;> cases d <;> cases e <;> cases f <;> simp_all <;> grind

end ExactMarker
