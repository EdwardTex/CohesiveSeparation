import FaceSwaps
import FaceOrientation

namespace FaceSlot
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceAnchor (tour)
variable {G : V → V → Prop} {z : V}

def before (G : V → V → Prop) (X : SetOf V) (x : V) := fun y => X y ∧ G y x

/-- If x points to y and both separately fit the order, some intermediate
    point must close a directed cycle or the whole extension is feasible. -/
theorem pivot (asym : ∀ x y, G x y → ¬G y x)
    (j : tour G (put X x)) (k : tour G (put X y)) (e : G x y)
    (i : ¬X x) (l : ¬X y) (bad : ¬tour G (put (put X x) y)) :
    ∃ z, X z ∧ G y z ∧ G z x := by
  apply Classical.byContradiction
  intro no
  have loop (v) : ¬G v v := fun t => asym _ _ t t
  have f (u) (t : X u) (g : G y u) : G x u :=
    (j.1 _ _ (.inr rfl) (.inl t) (fun r => i (r.symm ▸ t))).resolve_right
      (fun a => no ⟨_,t,g,a⟩)
  have h (u) (t : X u) (g : G u x) : G u y :=
    (k.1 _ _ (.inl t) (.inr rfl) (fun r => l (r ▸ t))).resolve_right
      (fun a => no ⟨_,t,a,g⟩)
  apply bad
  constructor
  · rintro u v (a|rfl) (b|rfl) n
    · exact j.1 _ _ a b n
    · exact a.elim (fun p => k.1 _ _ (.inl p) (.inr rfl) n) (fun p => .inl (p.symm ▸ e))
    · exact b.elim (fun p => k.1 _ _ (.inr rfl) (.inl p) n) (fun p => .inr (p.symm ▸ e))
    exact (n rfl).elim
  rintro u v w (a|rfl) (b|rfl) (c|rfl) r s
  · exact j.2 _ _ _ a b c r s
  · rcases a with a|rfl
    · rcases b with b|rfl
      · exact k.2 _ _ _ (.inl a) (.inl b) (.inr rfl) r s
      exact h _ a r
    exact e
  · rcases c with c|rfl
    · rcases a with a|rfl
      · exact k.2 _ _ _ (.inl a) (.inr rfl) (.inl c) r s
      exact f _ c s
    exact (asym _ _ e s).elim
  · exact (loop _ s).elim
  · rcases b with b|rfl
    · rcases c with c|rfl
      · exact k.2 _ _ _ (.inr rfl) (.inl b) (.inl c) r s
      exact (no ⟨_,b,r,s⟩).elim
    exact (asym _ _ e r).elim
  · exact (asym _ _ r s).elim
  · exact (loop _ r).elim
  exact (loop _ r).elim

theorem difference (g : Ground D) (asym : ∀ x y, G x y → ¬G y x)
    (j : tour G (put X x)) (k : tour G (put X y)) (e : G x y)
    (i : ¬X x) (l : ¬X y) (bad : ¬tour G (put (put X x) y))
    (ok : tour G (put (put (drop X z) x) y)) :
    num D (before G X x) = num D (before G X y)+1 := by
  obtain ⟨w,u,r,s⟩ := pivot asym j k e i l bad
  have eq : w=z := Classical.byContradiction fun n =>
    asym _ _ e (ok.2 y w x (.inr rfl) (.inl (.inl ⟨u,n⟩)) (.inl (.inr rfl)) r s)
  subst w
  have t : before G X x = put (before G X y) z := by
    refine antisym ?_ ?_
    · rintro v ⟨a,b⟩
      by_cases n : v=z
      · exact .inr n
      exact .inl ⟨a,ok.2 v x y (.inl (.inl ⟨a,n⟩)) (.inl (.inr rfl)) (.inr rfl) b e⟩
    rintro v (⟨a,b⟩|rfl)
    · have h := k.2 v y z (.inl a) (.inr rfl) (.inl u) b r
      exact ⟨a,j.2 v z x (.inl a) (.inl u) (.inr rfl) h s⟩
    exact ⟨u,s⟩
  rw [t,plus g _ (fun t => asym _ _ r t.2)]

theorem commute (X : SetOf V) (x y : V) : put (put X x) y = put (put X y) x :=
  antisym (by rintro _ ((t|t)|t); exact .inl (.inl t); exact .inr t; exact .inl (.inr t))
    (by rintro _ ((t|t)|t); exact .inl (.inl t); exact .inr t; exact .inl (.inr t))

theorem parity (g : Ground D) (asym : ∀ x y, G x y → ¬G y x)
    (j : tour G (put X x)) (k : tour G (put X y)) (n : x ≠ y)
    (i : ¬X x) (l : ¬X y) (bad : ¬tour G (put (put X x) y))
    (ok : tour G (put (put (drop X z) x) y)) :
    num D (before G X x)%2 ≠ num D (before G X y)%2 := by
  rcases ok.1 x y (.inl (.inr rfl)) (.inr rfl) n with h|h
  · have := difference g asym j k h i l bad ok
    omega
  rw [commute] at bad ok
  have := difference g asym k j h l i bad ok
  omega
end FaceSlot
