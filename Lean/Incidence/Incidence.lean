import BlockTools
import NetDelta

/- A bipartite graph of objects and support witnesses. Reachability
   through shared objects alone does not certify a change. -/
namespace Incidence
open DeltaFamily Cone
variable {A W : Type}

structure Graph (A W : Type) where
  obj : A → Prop
  wit : W → Prop
  edge : A → W → Prop

variable {G H : Graph A W} {k : Nat} {x : A}
def usable (G : Graph A W) (S : SetOf A) (x : A) (w : W) :=
  G.wit w ∧ G.edge x w ∧ ∀ y, G.edge y w → S y

def good (G : Graph A W) (k : Nat) (S : SetOf A) :=
  ∀ x, S x → G.obj x ∧ Many k (usable G S x)

def live (G : Graph A W) (k : Nat) (x : A) :=
  ∃ S, good G k S ∧ S x

theorem greatest : good G k (live G k) := by
  rintro a ⟨S,h,p⟩
  refine ⟨(h a p).1,BlockTools.mono ?_ (h a p).2⟩
  exact fun w e => ⟨e.1,e.2.1,fun y d => ⟨S,h,e.2.2 y d⟩⟩

structure Extends (G H : Graph A W) : Prop where
  objects : sub G.obj H.obj
  witnesses : sub G.wit H.wit
  fixed : ∀ w, G.wit w → ∀ a, G.edge a w ↔ H.edge a w
  complete : ∀ w, G.wit w → ∀ a, G.edge a w → G.obj a

theorem lift (e : Extends G H) (p : live G k x) : live H k x := by
  obtain ⟨S,h,b⟩ := p
  refine ⟨S,fun a t => ⟨e.objects _ (h a t).1,BlockTools.mono ?_ (h a t).2⟩,b⟩
  exact fun w u => ⟨e.witnesses _ u.1,(e.fixed _ u.1 _).mp u.2.1,
    fun y d => u.2.2 _ ((e.fixed _ u.1 _).mpr d)⟩

/-- A global change has a direct cause, even if the object in the
    original query is arbitrarily far from all new witnesses. -/
theorem boundary (e : Extends G H) :
    (∃ x, G.obj x ∧ live H k x ∧ ¬live G k x) ↔
    ∃ a w, G.obj a ∧ ¬live G k a ∧ ¬G.wit w ∧ usable H (live H k) a w := by
  constructor
  · rintro ⟨x,o,l,n⟩
    apply Classical.byContradiction
    intro no
    let S := fun y => G.obj y ∧ live H k y
    apply n
    refine ⟨S,?_,o,l⟩
    rintro a ⟨b,t⟩
    refine ⟨b,?_⟩
    by_cases p : live G k a
    · apply BlockTools.mono _ (greatest _ p).2
      exact fun w d => ⟨d.1,d.2.1,fun y u =>
        ⟨(greatest _ (d.2.2 y u)).1,lift e (d.2.2 y u)⟩⟩
    · apply BlockTools.mono _ (greatest _ t).2
      intro w d
      have c : G.wit w := Classical.byContradiction fun f => no ⟨a,w,b,p,f,d⟩
      exact ⟨c,(e.fixed _ c _).mpr d.2.1,fun y u =>
        ⟨e.complete _ c _ u,d.2.2 _ ((e.fixed _ c _).mp u)⟩⟩
  · rintro ⟨a,w,b,n,_,d⟩
    exact ⟨a,b,d.2.2 a d.2.1,n⟩
end Incidence
