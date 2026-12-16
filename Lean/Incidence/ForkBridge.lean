import DeltaFamily

namespace ForkBridge
open DeltaFamily
variable {V : Type} {L R H : SetOf V}

-- Two complete shores and one possible cross edge. H is empty or
-- its endpoints. The spare on each side keeps both shores maximal.
def link (L R H : SetOf V) : Family V :=
  fun A => sub A L ∨ sub A R ∨ sub A H

theorem classify (l : ¬sub L R) (r : ¬sub R L) (x : ¬sub L H) (y : ¬sub R H)
    (S : SetOf V) :
    maximal (link L R H) S ↔ S = L ∨ S = R ∨
      (S = H ∧ ¬sub H L ∧ ¬sub H R) := by
  constructor
  · rintro ⟨a,b⟩
    rcases a with a|a|a
    · exact .inl (antisym a (b L (.inl (reflSub L)) a))
    · exact .inr (.inl (antisym a (b R (.inr (.inl (reflSub R))) a)))
    have eq := antisym a (b H (.inr (.inr (reflSub H))) a)
    rw [eq] at b ⊢
    exact .inr (.inr ⟨rfl,fun t => x (b L (.inl (reflSub L)) t),
      fun t => y (b R (.inr (.inl (reflSub R))) t)⟩)
  rintro (rfl|rfl|⟨rfl,m,n⟩)
  · refine ⟨.inl (reflSub _),?_⟩
    rintro T (a|a|a) h
    · exact a
    · exact (l (comp h a)).elim
    exact (x (comp h a)).elim
  · refine ⟨.inr (.inl (reflSub _)),?_⟩
    rintro T (a|a|a) h
    · exact (r (comp h a)).elim
    · exact a
    exact (y (comp h a)).elim
  · refine ⟨.inr (.inr (reflSub _)),?_⟩
    rintro T (a|a|a) h
    · exact (m (comp h a)).elim
    · exact (n (comp h a)).elim
    exact a

theorem shores {A : SetOf V}
    (all : ∀ a, A a → L a ∨ R a)
    (cross : ∀ a b, A a → A b → L a → R b → H a ∧ H b) :
    link L R H A := by
  by_cases l : sub A L
  · exact .inl l
  by_cases r : sub A R
  · exact .inr (.inl r)
  have outside : ∀ S, ¬sub A S → ∃ a, A a ∧ ¬S a :=
    fun _ n => Classical.byContradiction fun t =>
      n (fun a g => Classical.byContradiction fun s => t ⟨a,g,s⟩)
  obtain ⟨a,u,e⟩ := outside _ r
  obtain ⟨b,v,f⟩ := outside _ l
  refine .inr (.inr ?_)
  intro z q
  rcases all _ q with g|g
  · exact (cross z b q v g ((all _ v).resolve_left f)).1
  exact (cross a z u q ((all _ u).resolve_right e) g).2

-- One useful row may be probed several times. Its helper is
-- never probed and hence contributes no cross edge.
theorem hit {I J : Type} (M : I → J → Prop) (u : I → Prop) (j : J)
    (a : I) (m : u a ∧ M a j)
    (single : ∀ i k, u i → u k → M i j → M k j → i = k)
    (i k : I) :
    (i = k ∧ u i ∧ M i j) ↔ i = a ∧ k = a := by
  constructor
  · rintro ⟨rfl,h,t⟩
    exact ⟨single _ _ h m.1 t m.2,single _ _ h m.1 t m.2⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,m⟩

end ForkBridge
