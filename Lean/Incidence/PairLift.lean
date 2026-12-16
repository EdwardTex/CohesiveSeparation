import PairWalk
import RootPeel

/- Filter out a row if a nonreceiver lacks its external certificate.
   The remaining row can have zero, one or two receiving spokes, and
   an optional receiving base. -/
namespace PairLift
open PairWalk DeltaFamily
variable {S E K W : Type}

structure Rows (S E K W : Type) where
  key : S → K
  spoke : W → S → Prop
  base : W → E → Prop
  gives : W → S → K
  other : W → S → Option S
  shape : ∀ w a, spoke w a → ∀ b, other w a = some b →
    spoke w b ∧ other w b = some a ∧ gives w a = key b
  single : ∀ w a, spoke w a → other w a = none → ∀ b, spoke w b → b = a
  both : ∀ w a, spoke w a → ∀ b, other w a = some b →
    ∀ c, spoke w c → c = a ∨ c = b

variable (T : Rows S E K W)

def link : Link S K where
  key := T.key
  edge a b := ∃ w, T.spoke w a ∧ T.other w a = some b
  symm := by
    rintro a b ⟨w,p,q⟩
    exact ⟨w,(T.shape w a p b q).1,(T.shape w a p b q).2.1⟩
  fixed a k := ∃ w, T.spoke w a ∧ T.other w a = none ∧ T.gives w a = k

def induces (P : SetOf S) (e : E) :=
  ∃ w, T.base w e ∧ sub (T.spoke w) P

def useRow (P : SetOf S) (B : SetOf E) (a : S) (k : K) :=
  ∃ w, T.spoke w a ∧ T.gives w a = k ∧ sub (T.spoke w) P ∧ sub (T.base w) B

-- Arbitrary extra base contributions and peer-only rows are allowed.
-- The hypotheses on the whole system specify just the focal star and
-- the availability of two copies in the reverse direction.
variable {P : SetOf S} {B : SetOf E} {a : S} {k : K}

theorem project (u : useRow T P B a k) : offer (link T) P a k := by
  obtain ⟨w,p,e,d,_⟩ := u
  cases h : T.other w a with
  | none => exact .inl ⟨w,p,h,e⟩
  | some b =>
    obtain ⟨q,_,r⟩ := T.shape w a p b h
    exact .inr ⟨b,⟨w,p,h⟩,r.symm.trans e,d b q⟩

theorem realize (p : P a) (u : offer (link T) P a k) :
    useRow T P (induces T P) a k := by
  have lift : ∀ w, T.spoke w a → T.gives w a = k → sub (T.spoke w) P →
      useRow T P (induces T P) a k :=
    fun w t e d => ⟨w,t,e,d,fun b m => ⟨w,m,d⟩⟩
  rcases u with ⟨w,t,h,e⟩|⟨b,⟨w,t,h⟩,e,q⟩
  · exact lift w t e (fun c v => (T.single w a t h c v).symm ▸ p)
  apply lift w t ((T.shape w a t b h).2.2.trans e)
  intro c v
  rcases T.both w a t b h c v with rfl|rfl
  · exact p
  exact q

theorem down (h : ∀ x, P x → pair (useRow T P B x)) : sub P (core (link T)) := by
  intro x p
  refine ⟨P,p,fun y q => ?_⟩
  obtain ⟨i,j,r,s,n⟩ := h y q
  exact ⟨i,j,project T r,project T s,n⟩

theorem up : ∀ x, core (link T) x →
    pair (useRow T (core (link T)) (induces T (core (link T))) x) := by
  intro x h
  obtain ⟨D,p,t⟩ := h
  have push : ∀ i, offer (link T) D x i → offer (link T) (core (link T)) x i := by
    rintro i (f|⟨y,e,r,q⟩)
    · exact .inl f
    exact .inr ⟨y,e,r,D,q,t⟩
  obtain ⟨i,j,v,u,n⟩ := t x p
  have live : core (link T) x := ⟨D,p,t⟩
  exact ⟨i,j,realize T live (push i v),realize T live (push j u),n⟩

-- Copy every selected spoke to each centre. A single induced row
-- gives two distinct centre keys at every receiving base.
theorem copies {U : Type} (x y : U) (ne : x ≠ y) (e : E)
    (h : induces T P e) :
    pair (fun u => ∃ w, T.base w e ∧ sub (T.spoke w) ((fun _ : U => P) u)) :=
  ⟨x,y,h,h,ne⟩

theorem exactStar (ok : ∀ x, P x → pair (useRow T P B x))
    (lift : ∀ D, (∀ x, D x → pair (useRow T D (induces T D) x)) →
      sub D P ∧ sub (induces T D) B) :
    P = core (link T) ∧ sub (induces T P) B := by
  have g := lift _ (up T)
  have e := antisym (down T ok) g.1
  exact ⟨e,e.symm ▸ g.2⟩

end PairLift
