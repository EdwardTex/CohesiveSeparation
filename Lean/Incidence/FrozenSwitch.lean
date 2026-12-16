import PairShadow
import PairRelay
import CloneCone

namespace FrozenSwitch
open Cone PairRelay
variable {A : Type} {D : A → Prop} {R : A → A → A → Prop}

def both (R : A → A → A → Prop) (a b c : A) := R a b c ∧ R b a c

-- A receiving recipe in a sink cannot have a nonreceiver.
theorem sink (sym : ∀ a b c, R a b c → R a c b)
    (rule : PairShadow.Rule (both R))
    (closed : ∀ a b c, D a → R a b c → D b ∧ R b a c)
    (used : ∃ a b c, D a ∧ R a b c)
    (notFull : ¬∀ a b c, R a b c) :
    ∃ a b c z, D a ∧ D b ∧ D c ∧ R a b c ∧ R b a c ∧ R c a b ∧
      ¬R a z c ∧ ¬R c a z := by
  obtain ⟨x,y,w,t,p⟩ := used
  obtain ⟨a,b,c,z,h,⟨q,r⟩,n⟩ := PairShadow.block rule
    (fun i j k v s => (closed i j k v s.1).1)
    ⟨x,y,w,t,p,(closed x y w t p).2⟩ (fun e => notFull fun i j k => (e i j k).1)
  obtain ⟨u,v⟩ := closed _ _ _ h (sym _ _ _ q)
  have no : ¬R a z c := fun e => n ⟨e,(closed _ _ _ h e).2⟩
  exact ⟨a,b,c,z,h,(closed _ _ _ h q).1,u,q,r,v,no,
    fun e => no (sym _ _ _ (closed _ _ _ u e).2)⟩

-- In a mixed segment, either the substitute is dead or it
-- cannot supply its predecessor. Two side patterns are identical.
theorem detour {a z c : A} {live useSide : Prop}
    (bad : ¬both R a z c) (take : live → R z a c)
    (need : useSide → live ∧ R a z c) : ¬useSide :=
  fun h => bad ⟨(need h).2,take (need h).1⟩

-- On a purely strict segment, a surviving substitute has to use
-- the downstream triangle. That triangle cannot support both ends.
theorem strict {a c d f : A} {live upstream downstream : Prop}
    (first : ¬both R a a c) (second : ¬both R a d f)
    (take : live → R a a c ∨ R a d f)
    (useFirst : upstream → R a a c)
    (useLast : downstream → live ∧ R d a f) : ¬upstream ∧ ¬downstream := by
  have n : ¬R a a c := fun h => first ⟨h,h⟩
  exact ⟨fun p => n (useFirst p),
    fun q => second ⟨(take (useLast q).1).resolve_left n,(useLast q).2⟩⟩

-- The same gate works at every positive number of replicated
-- paths. One particular path exists only after the insertion.
def fan (k n : Nat) (mark : Fin k) (active input : Prop) :=
  Many k (fun i : Fin k => ∃ xs : List Prop, xs.length = n ∧
    valid True xs input ∧ first xs input ∧ (i = mark → active))

theorem gate {k n : Nat} {mark : Fin k} {active input : Prop} :
    fan k n mark active input ↔ active ∧ input := by
  constructor
  · intro h
    obtain ⟨xs,_,v,p,q⟩ := CloneCone.allUsed h mark
    exact ⟨q rfl,force xs True input v p⟩
  rintro ⟨a,b⟩
  obtain ⟨xs,m,v,p⟩ := fill n True input trivial b
  exact ⟨id,fun _ => ⟨xs,m,v,p,fun _ => a⟩,fun _ _ e => e⟩

-- At quota k one alternative and k-1 distinct permanent keys
-- are sufficient, and a notFull collection of copies is not.
theorem missing {k : Nat} {P : Fin k → Prop} (mark : Fin k) (h : ¬P mark) :
    ¬Many k P := fun p => h (CloneCone.allUsed p mark)

end FrozenSwitch
