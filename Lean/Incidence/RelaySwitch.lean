import RelayJoin
import RelayBudget

namespace RelaySwitch
open BlendUnit BlendScale RelayJoin
variable {V : Type} {A L : SetE V} {e B C E : Edge V} {a b : V}

-- An off certificate orders the forbidden simplices in three rounds.
-- Triangle partners must themselves belong to a surviving simplex.
def allowed (A : SetE V) (ban : Edge V → Prop) : SetE V :=
  fun e => ∃ D, full A D ∧ ¬ban D ∧ facets D e

def fails (A : SetE V) (ban next : Edge V → Prop) :=
  ∀ D, full A D → next D → ∃ e, facets D e ∧ ¬hits (allowed A ban) e

theorem remove {ban next : Edge V → Prop}
    (step : fails A ban next) (sub : ∀ x, L x → A x)
    (v : feasible L) (dead : ∀ D, full L D → ¬ban D) :
    ∀ D, full L D → ¬next D := by
  intro D allD tag
  have lift : ∀ F, full L F → full A F := fun _ h i m => sub _ (h i m)
  have inc : ∀ f, L f → allowed A ban f := by
    intro f m
    obtain ⟨F,i,k,h,u⟩ := (v f m).1
    exact ⟨F,lift F u,dead F u,i,k,h⟩
  obtain ⟨_,⟨i,k,rfl⟩,no⟩ := step D (lift D allD) tag
  exact no (move inc (v _ (allD i k)).2)

structure Off (A : SetE V) (C : Edge V) (P Q : Edge V → Prop) : Prop where
  first : fails A (fun _ => False) P
  second : fails A P (fun D => P D ∨ Q D)
  last : fails A (fun D => P D ∨ Q D) (fun D => D = C)
  unique : ∀ e, facets C e → ∀ D, full A D → facets D e → D = C

theorem off {P Q} (cert : Off A C P Q) (m : facets C e) : ¬kept A e := by
  rintro ⟨L,s,v,u⟩
  have d := remove cert.first s v (fun _ _ f => f)
  have j := remove cert.second s v d
  obtain ⟨F,i,k,h,r⟩ := (v e u).1
  exact remove cert.last s v j F r (cert.unique _ m _ (fun x y => s _ (r x y)) ⟨i,k,h⟩)

theorem on (h : MeetTwo B C a b) (u : full A B) (v : full A C)
    (m : facets C e) : kept A e := by
  refine ⟨_,?_,joined h,.inr m⟩
  rintro _ (⟨i,k,rfl⟩|⟨i,k,rfl⟩)
  · exact u _ k
  · exact v _ k

theorem signal {P Q} (cert : Off A C P Q)
    (h : MeetTwo B C a b) (u : full (BlendUnit.insert A E) B)
    (v : full A C) (m : facets C e) (enabled : Prop) :
    kept (fun f => A f ∨ (enabled ∧ f = E)) e ↔ enabled := by
  constructor
  · rintro ⟨L,s,t,l⟩
    exact Classical.byContradiction fun n => off cert m
      ⟨L,fun x y => (s x y).elim id (fun b => False.elim (n b.1)),t,l⟩
  · intro en
    exact on h (fun x k => (u x k).elim Or.inl (fun z => .inr ⟨en,z⟩))
      (fun x k => .inl (v x k)) m

end RelaySwitch
