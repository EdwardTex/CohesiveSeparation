import LocalRules

/- The two sides of a split are already transitive. A selected pivot
   between them forces the direction of every crossing pair. -/
namespace NetMerge
open DeltaFamily LocalRules
variable {V : Type} {A : V → V → Prop} {L R : SetOf V} {x : V}

def join (L R : SetOf V) : SetOf V := fun z => L z ∨ R z

theorem concat (asym : ∀ a b, A a b → ¬A b a)
    (l : tournament A L) (r : tournament A R) (h : ∀ a, L a → ∀ b, R b → A a b) :
    tournament A (join L R) := by
  constructor
  · rintro a (i|i) b (j|j) n
    · exact l.1 a i b j n
    · exact .inl (h a i b j)
    · exact .inr (h b j a i)
    · exact r.1 a i b j n
  · rintro a (i|i) b (j|j) c (k|k) u v
    · exact l.2 a i b j c k u v
    · exact h a i c k
    · exact (asym c b (h c k b j) v).elim
    · exact h a i c k
    · exact (asym b a (h b j a i) u).elim
    · exact (asym b a (h b j a i) u).elim
    · exact (asym c b (h c k b j) v).elim
    · exact r.2 a i b j c k u v

theorem pivot (asym : ∀ a b, A a b → ¬A b a)
    (l : tournament A L) (r : tournament A R)
    (u : ∀ a, L a → A a x) (v : ∀ b, R b → A x b) :
    tournament A (join (join L (fun z => z = x)) R) ↔
    ∀ a, L a → ∀ b, R b → A a b := by
  refine ⟨fun h a i b j => h.2 a (.inl (.inl i)) x (.inl (.inr rfl))
    b (.inr j) (u a i) (v b j), fun h => ?_⟩
  have t : tournament A (fun z => z = x) := by
    constructor
    · rintro _ rfl _ rfl n
      exact (n rfl).elim
    · rintro _ rfl _ rfl _ rfl w _
      exact w
  have m := concat asym l t (by rintro a i _ rfl; exact u a i)
  apply concat asym m r
  rintro a (i|rfl) b j
  · exact h a i b j
  · exact v b j
end NetMerge
