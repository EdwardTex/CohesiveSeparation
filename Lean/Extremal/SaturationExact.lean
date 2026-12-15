import LastCase
open Layers Flat Pivot FivePoint MoonBound Tight FrozenBound
namespace SaturationExact
variable {V : Type} {D : List V} {G H : Rel V}

theorem upper (a : Sym G) (b : Sym H) (sub : Sub G H)
    (loop : ∀ x, G x x = false ∧ H x x = false) (nd : D.Nodup)
    (all : ∀ x, x ∈ D) (n : 9 ≤ D.length) (fr : Frozen D G H)
    {L : Family V} (nf : L.Nodup) (ok : ∀ S ∈ L, Change D G H S) :
    3*L.length ≤ 5*g D.length := by
  apply finish all _ nf ok
  rcases reduce a b sub loop nd all n fr with h|cl
  · exact h
  exact LastCase.cluster (simpleNeg b) (simpleNeg a)
    (fun x y e => ⟨e.1,fun t => e.2 (sub _ _ t)⟩) nd all n cl

def Realized (n budget d : Nat) : Prop :=
  ∃ (V : Type) (D : List V) (G H : Rel V) (E : List (V×V)) (L : Family V),
    D.length = n ∧ D.Nodup ∧ (∀ x, x ∈ D) ∧ Sym G ∧ Sym H ∧
    (∀ x, G x x = false ∧ H x x = false) ∧ Insert G H E ∧ E.length ≤ budget ∧
    E.Nodup ∧ Frozen D G H ∧ L.Nodup ∧ (∀ S, S ∈ L ↔ Change D G H S) ∧ L.length = d

theorem saturation (n budget : Nat) (hn : 9 ≤ n) (hb : 2 ≤ budget) :
    Realized n budget (5*g (n-3)) ∧
    ∀ d, Realized n budget d → d ≤ 5*g (n-3) := by
  have e := plus (n-3) (by omega)
  rw [show n-3+3=n by omega] at e
  constructor
  · obtain ⟨V,D,G,H,E,L,t,nd,all,a,b,loop,p,c,q,fr,nf,eq,len⟩ := sharp n hn
    exact ⟨V,D,G,H,E,L,t,nd,all,a,b,loop,p,by omega,q,fr,nf,eq,by omega⟩
  intro d h
  obtain ⟨V,D,G,H,E,L,t,nd,all,a,b,loop,p,_,_,fr,nf,eq,len⟩ := h
  have k := upper a b (fun x y z => (p.2 x y).mpr (.inl z)) loop nd all
    (by omega) fr nf (fun S m => (eq S).mp m)
  rw [t] at k; omega

#print axioms upper
#print axioms saturation
#print axioms CoreTruss.coreOnly
#print axioms CoreTruss.trussOnly
end SaturationExact
