import DeltaFamily

/- A CNF clause is an incidence relation between its name and signed
   literals. Duplicated clauses and empty clauses are allowed. -/
namespace LossSAT
open DeltaFamily
variable {I C : Type}
abbrev Formula (I C : Type) := C → I → Bool → Prop
def Sat (F : Formula I C) (f : I → Bool) := ∀ c, ∃ i, F c i (f i)
inductive Point (I C : Type)
  | x | y | shield | lit (i : I) (b : Bool) | clause (c : C)
open Point
variable {F : Formula I C} {S : SetOf (Point I C)} {f : I → Bool}

/- Reflexive compatibility in the graph after xy is inserted. -/
def ok (F : Formula I C) : Point I C → Point I C → Prop
  | lit i b, lit j d => i = j → b = d
  | lit i b, clause c | clause c, lit i b => ¬F c i b
  | x, shield | shield, x | y, clause _ | clause _, y => False
  | _, _ => True

theorem sym (F : Formula I C) (a b : Point I C) : ok F a b → ok F b a := by
  cases a <;> cases b <;> simp [ok] <;> grind

theorem loop (F : Formula I C) (a : Point I C) : ok F a a := by
  cases a <;> simp [ok]

def valid (F : Formula I C) : Family (Point I C) :=
  fun S => ∀ a, S a → ∀ b, S b → ok F a b
def ends : SetOf (Point I C) := fun a => a = x ∨ a = y
def sheet (f : I → Bool) : SetOf (Point I C)
  | x | y => True
  | lit i b => b = f i
  | _ => False

theorem her (F : Formula I C) : hereditary (valid F) :=
  fun _ _ h p a u b v => p a (h a u) b (h b v)

theorem extend {a : Point I C} (p : valid F S)
    (q : ∀ z, S z → ok F a z) : valid F (put S a) := by
  rintro u (m|rfl) v (n|rfl)
  · exact p _ m _ n
  · exact sym _ _ _ (q _ m)
  · exact q _ n
  · exact loop _ _

theorem endpoints (f : I → Bool) : sub (ends (I:=I) (C:=C)) (sheet f) := by
  rintro z (rfl|rfl) <;> trivial

theorem feasible (F : Formula I C) (f : I → Bool) : valid F (sheet f) := by
  intro a m b n
  cases a <;> cases b <;> simp [sheet,ok] at * <;> grind

theorem covers (p : valid F S) (e : sub ends S) :
    ∃ f, sub S (sheet f) := by
  classical
  let f := fun i => decide (S (lit i true))
  refine ⟨f,?_⟩
  rintro (_|_|_|⟨i,b⟩|c) h
  · trivial
  · trivial
  · exact p x (e _ (.inl rfl)) _ h
  · cases b with
    | false =>
      have n : ¬S (lit i true) := fun m => Bool.false_ne_true (p _ h _ m rfl)
      simp [f,sheet,n]
    | true => simp [f,sheet,h]
  · exact p y (e _ (.inr rfl)) _ h

theorem sheetEq (p : sub (sheet (C:=C) f) (sheet g)) : f = g := by
  funext i
  exact p (lit i (f i)) rfl

theorem births : birth (valid F) ends S ↔ ∃ f, S = sheet f := by
  rw [birthIff]
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨f,s⟩ := covers m.1 e
    exact ⟨f,antisym s (m.2 _ (feasible _ _) s)⟩
  · rintro ⟨g,rfl⟩
    refine ⟨⟨feasible _ _,?_⟩,endpoints _⟩
    intro T p t
    obtain ⟨f,s⟩ := covers p (comp (endpoints _) t)
    rw [sheetEq (comp t s)]
    exact s

theorem ySide (F : Formula I C) (f : I → Bool) :
    ¬ maximal (old (valid F) ends) (drop (sheet f) x) := by
  intro m
  have q : old (valid F) ends (put (drop (sheet f) x) shield) := by
    constructor
    · apply extend m.1.1
      rintro z ⟨p,n⟩
      cases z <;> simp [ok,sheet] at *
    · intro h
      simpa [put,drop] using h x (.inl rfl)
  exact (m.2 _ q (fun _ a => .inl a) shield (.inr rfl)).1

theorem xSide : maximal (old (valid F) ends) (drop (sheet f) y) ↔ Sat F f := by
  have s : valid F (drop (sheet f) y) :=
    her F _ _ (fun _ a => a.1) (feasible F f)
  constructor
  · intro m c
    apply Classical.byContradiction
    intro n
    have q : old (valid F) ends (put (drop (sheet f) y) (clause c)) := by
      constructor
      · apply extend s
        rintro z ⟨p,h⟩
        cases z <;> simp [sheet,ok] at *
        rename_i i b
        exact fun a => n i (by simpa [p] using a)
      · intro h
        simpa [put,drop] using h y (.inr rfl)
    exact (m.2 _ q (fun _ a => .inl a) _ (.inr rfl)).1
  · intro sat
    refine ⟨⟨s,fun h => (h y (.inr rfl)).2 rfl⟩,?_⟩
    intro T p a
    have hx : T x := a x ⟨trivial,by simp⟩
    have litT : ∀ i, T (lit i (f i)) := fun i => a _ ⟨rfl,by simp⟩
    rintro (_|_|_|⟨i,b⟩|c) h
    · exact ⟨trivial,by simp⟩
    · exact (p.2 (by rintro z (rfl|rfl) <;> assumption)).elim
    · exact (show False from p.1 x hx _ h).elim
    · exact ⟨p.1 _ h _ (litT i) rfl,by simp⟩
    · obtain ⟨i,w⟩ := sat c
      exact (p.1 _ h _ (litT i) w).elim

theorem losses : loss (valid F) ends S ↔ ∃ f, Sat F f ∧ S = drop (sheet f) y := by
  rw [lossIff (her _)]
  constructor
  · rintro ⟨m,T,z,b,t,rfl⟩
    obtain ⟨f,rfl⟩ := births.mp b
    rcases t with rfl|rfl
    · exact (ySide _ _ m).elim
    · exact ⟨f,xSide.mp m,rfl⟩
  · rintro ⟨f,p,rfl⟩
    exact ⟨xSide.mpr p,_,y,births.mpr ⟨f,rfl⟩,.inr rfl,rfl⟩

theorem lossInjective {g : I → Bool}
    (e : drop (sheet (C:=C) f) y = drop (sheet g) y) : f = g := by
  funext i
  have p : drop (sheet (C:=C) f) y (lit i (f i)) := ⟨rfl,by simp⟩
  rw [e] at p
  exact p.1
end LossSAT
