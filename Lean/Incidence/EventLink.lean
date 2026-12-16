import BlockTools

/- S indexes spokes, E indexes base events. A row (s,t,e) denotes a
   witness shared by the two spokes and e. Outside support at a base
   can be arbitrary. A saturated set of copies makes it irrelevant. -/
namespace EventLink
open Cone
variable {S E U I K B : Type}

structure Link (S E U I K B : Type) where
  row : S → S → E → Prop
  present : U → S → Prop
  need : I → Nat
  key : I → S → S → E → K
  base : I → U → S → S → E → B
  extra : I → E → B → Prop

variable (L : Link S E U I K B) (x : U)

def enough (P : S → Prop) (T : E → Prop) (s : S) :=
  ∀ i, Many (L.need i) (fun k => ∃ t e, L.row s t e ∧ P t ∧ T e ∧ L.key i s t e = k)

def dense (P : S → Prop) :=
  ∀ s, P s → L.present x s ∧ enough L P (fun _ => True) s

def good (R : U → S → Prop) (T : E → Prop) :=
  (∀ u s, R u s → L.present u s ∧ enough L (R u) T s) ∧
  ∀ e, T e → ∀ i, Many (L.need i) (fun b => L.extra i e b ∨
    ∃ u s t, L.row s t e ∧ R u s ∧ R u t ∧ L.base i u s t e = b)

def covers (u : U) := ∀ s, L.present x s → L.present u s

def saturated :=
  ∀ s t e, L.row s t e → L.present x s → L.present x t →
    ∀ i, Many (L.need i) (fun b => ∃ u, covers L x u ∧ L.base i u s t e = b)

def induced (P : S → Prop) (e : E) := ∃ s t, L.row s t e ∧ P s ∧ P t

theorem restrict {R T} (h : good L R T) : dense L x (R x) := by
  intro s p
  refine ⟨(h.1 x s p).1,fun i => BlockTools.mono ?_ ((h.1 x s p).2 i)⟩
  rintro k ⟨t,e,r,q,_,m⟩
  exact ⟨t,e,r,q,trivial,m⟩

theorem expand (sat : saturated L x) {P} (h : dense L x P) :
    good L (fun u s => covers L x u ∧ P s) (induced L P) := by
  constructor
  · rintro u s ⟨c,p⟩
    refine ⟨c s (h s p).1,fun i => BlockTools.mono ?_ ((h s p).2 i)⟩
    rintro k ⟨t,e,r,q,_,m⟩
    exact ⟨t,e,r,⟨c,q⟩,⟨s,t,r,p,q⟩,m⟩
  · rintro e ⟨s,t,r,p,q⟩ i
    apply BlockTools.mono _ (sat s t e r (h s p).1 (h t q).1 i)
    rintro b ⟨u,c,m⟩
    exact Or.inr ⟨u,s,t,r,⟨c,p⟩,⟨c,q⟩,m⟩

theorem localCore (sat : saturated L x) (s : S) :
    (∃ R T, good L R T ∧ R x s) ↔ ∃ P, dense L x P ∧ P s := by
  constructor
  · rintro ⟨R,T,g,h⟩
    exact ⟨R x,restrict L x g,h⟩
  rintro ⟨P,d,p⟩
  exact ⟨_,_,expand L x sat d,fun _ h => h,p⟩

-- Without first contact, each promoted spoke retains its quota.
-- z is the inserted spoke, old marks the original feasible spokes.
theorem contact {P old : S → Prop} {base : E → Prop} {z : S}
    (d : dense L x P)
    (no : ∀ t e, L.row z t e → P z → P t → old t ∧ base e)
    (sym : ∀ s t e, L.row s t e → L.row t s e)
    (s : S) (p : P s) (n : ¬old s) :
    enough L (fun t => P t ∧ t ≠ z) (fun _ => True) s := by
  intro i
  apply BlockTools.mono _ ((d s p).2 i)
  rintro k ⟨t,e,r,q,_,m⟩
  refine ⟨t,e,r,⟨q,?_⟩,trivial,m⟩
  intro eq
  subst t
  exact n (no s e (sym s z e r) q p).1

end EventLink
