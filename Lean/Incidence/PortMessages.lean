import DemandCycle

/- A state (u,i,v) asks whether v can serve u over port i.
   Keep actual vertex names to distinguish two neighbours on the same port. -/
namespace PortMessages
open DemandCycle DeltaFamily Cone
variable {V I : Type} [DecidableEq I]

structure Host (V I : Type) extends System V I where
  rev : I → I
  inv : ∀ i, rev (rev i) = i
  back : ∀ u i v, edge u i v → edge v (rev i) u

variable (G : Host V I)

def residual (k : Nat) (b j : I) := if j = b then k - 1 else k

def other (P : V → Prop) (u : V) (b j : I) (w : V) :=
  P w ∧ (j = b → w ≠ u)

theorem discard {u : V} {k : Nat} {P : V → Prop} {b j : I} (m : Many k P) :
    Many (residual k b j) (other P u b j) := by
  by_cases e : j = b
  · subst j
    cases k with
    | zero => simp only [residual, if_pos rfl, Nat.zero_sub]; exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n =>
      simp only [residual,if_pos rfl,Nat.add_sub_cancel]
      exact BlockTools.mono (fun _ p => ⟨p.1,fun _ => p.2⟩) (UniformChange.remove m u)
  · rw [residual,if_neg e]
    exact BlockTools.mono (fun _ p => ⟨p,fun h => (e h).elim⟩) m

theorem restore {u : V} {k : Nat} {P : V → Prop} {b j : I}
    (m : Many (residual k b j) (other P u b j)) (parent : j = b → P u) :
    Many k P := by
  by_cases e : j = b
  · subst j
    cases k with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n =>
      simp only [residual,if_pos rfl,Nat.add_sub_cancel] at m
      apply BlockTools.mono _ (BlockTools.addOne u m (fun p => p.2 rfl rfl))
      rintro _ (rfl|p)
      · exact parent rfl
      exact p.1
  · rw [residual,if_neg e] at m
    exact BlockTools.mono (fun _ p => p.1) m

abbrev Rel (V I : Type) := V → I → V → Prop

def child (R : Rel V I) (v : V) (j : I) (w : V) := G.edge v j w ∧ R v j w

def test (R : Rel V I) (u : V) (i : I) (v : V) :=
  ∀ j, Many (residual (G.need v j) (G.rev i) j)
    (other (child G R v j) u (G.rev i) j)

def msg (u : V) (i : I) (v : V) :=
  ∃ R, (∀ x j y, R x j y → test G R x j y) ∧ R u i v

def root (u : V) := ∀ i, Many (G.need u i) (child G (msg G) u i)

theorem expand {u i v} (m : msg G u i v) : test G (msg G) u i v := by
  obtain ⟨R,ok,t⟩ := m
  intro j
  exact BlockTools.mono (fun w p => ⟨⟨p.1.1,R,ok,p.1.2⟩,p.2⟩) (ok _ _ _ t j)

theorem send {u} (h : root G u) (v : V) (i : I) : msg G v i u := by
  refine ⟨fun x j y => root G y ∨ msg G x j y,?_,Or.inl h⟩
  intro x j y p d
  have a : test G (msg G) x j y :=
    p.elim (fun m e => discard (m e)) (expand G)
  exact BlockTools.mono (fun w q => ⟨⟨q.1.1,Or.inr q.1.2⟩,q.2⟩) (a d)

theorem liftChild {u i v} (h : root G u) (e : G.edge u i v)
    (m : msg G u i v) : root G v := by
  intro j
  apply restore (expand G m j)
  rintro rfl
  exact ⟨G.back _ _ _ e,send G h _ _⟩

theorem reconstruct (u : V) : live G.toSystem u ↔ root G u := by
  constructor
  · intro h i
    apply BlockTools.mono _ (greatest u h i)
    rintro v ⟨e,p⟩
    refine ⟨e,fun _ _ y => live G.toSystem y,?_,p⟩
    intro x j y q b
    exact discard (greatest y q b)
  · intro h
    refine ⟨root G,?_,h⟩
    intro v p i
    exact BlockTools.mono (fun w q => ⟨q.1,liftChild G p q.1 q.2⟩) (p i)

end PortMessages
