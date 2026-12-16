import QuietJoin
import RelayBudget

namespace QuietCut
open BlendScale BlendUnit RelayJoin RelayBudget
variable {V : Type} {a c : V} {B F G : Edge V}

-- A putative triangle must spend one of its three omissions at
-- every common point. Two other facets have only two omissions.
def barrier (e F G : Edge V) :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ QuietJoin.across e F G x ∧
    QuietJoin.across e F G y ∧ QuietJoin.across e F G z

theorem blocked {e f g : Edge V} (bar : barrier e F G)
    (u : facets F f) (v : facets G g) : ¬tri e f g := by
  obtain ⟨x,y,z,xy,yz,xz,h,i,j⟩ := bar
  obtain ⟨s,_,rfl⟩ := u
  obtain ⟨t,_,rfl⟩ := v
  intro r
  have hole (b : V) (k : QuietJoin.across e F G b) : b = s ∨ b = t := by
    by_cases w : b = s
    · exact .inl w
    exact .inr (Classical.byContradiction fun d =>
      r.2.2.2 ⟨b,k.1,⟨k.2.1,w⟩,k.2.2,d⟩)
  rcases hole x h with rfl|rfl <;> rcases hole y i with q|q <;>
    rcases hole z j with l|l <;> first | exact xy q.symm | exact xz l.symm |
      exact yz (q.trans l.symm)

-- live indexes the complete local simplices, not individual records.
def paid (live : Edge V → Prop) (a c : V) (request : Prop) :=
  ∀ D, live D → ∀ e, facets D e → (request ∧ e a ∧ e c) ∨
    ∃ F G f g, live F ∧ live G ∧ facets F f ∧ facets G g ∧ tri e f g

def wall (pool : Edge V → Prop) (D : Edge V) (a c : V) (request : Prop) :=
  ∃ e, facets D e ∧ ¬(request ∧ e a ∧ e c) ∧
    ∀ F G, pool F → pool G → barrier e F G

theorem exclude {live pool : Edge V → Prop} {request : Prop}
    (ok : paid live a c request) (sub : ∀ S, live S → pool S)
    (w : wall pool B a c request) : ¬live B := by
  obtain ⟨e,k,n,r⟩ := w
  intro active
  obtain ⟨F,G,f,g,h,i,u,v,t⟩ := (ok B active e k).resolve_left n
  exact blocked (r F G (sub F h) (sub G i)) u v t

-- A first round kills the exceptional backups. A second kills the
-- remaining backups. Without both conditions a third kills the rest.
theorem necessary {live first second last : Edge V → Prop} {request edit : Prop}
    (ok : paid live a c request)
    (sub : ∀ S, live S → first S)
    (one : ∀ D, first D → ¬second D → wall first D a c request)
    (two : ∀ D, second D → ¬last D → wall second D a c request)
    (three : ¬(edit ∧ request) → ∀ D, last D → wall last D a c request)
    (nonempty : ∃ S, live S) : edit ∧ request := by
  have shrink {P Q : Edge V → Prop} (u : ∀ S, live S → P S)
      (v : ∀ D, P D → ¬Q D → wall P D a c request) : ∀ S, live S → Q S :=
    fun S h => Classical.byContradiction fun n => exclude ok u (v _ (u S h) n) h
  have rest := shrink (shrink sub one) two
  obtain ⟨S,h⟩ := nonempty
  exact Classical.byContradiction fun n => exclude ok rest (three n _ (rest _ h)) h

end QuietCut
