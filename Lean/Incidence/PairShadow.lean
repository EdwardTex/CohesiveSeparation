import RootPeel

namespace PairShadow
open DeltaFamily RootPeel
variable {A : Type} {C : A → A → A → Prop} {D : SetOf A}

-- C a b c means both first positions receive. In a triangle two
-- equal-type positions are interchangeable.
structure Rule (C : A → A → A → Prop) : Prop where
  swap : ∀ a b c, C a b c → C b a c
  repeatType : ∀ a b, C a b a → C a a b

-- If every mutual step in a component tolerates every replacement,
-- then the entire alphabet belongs to it and every pattern is full.
theorem total (sym : Rule C)
    (within : ∀ a b c, D a → C a b c → D b)
    (pair : ∃ a b c, D a ∧ C a b c)
    (replace : ∀ a b c t, D a → C a b c → C a t c) :
    (∀ a, D a) ∧ ∀ a b c, C a b c := by
  obtain ⟨a,b,c,p,e⟩ := pair
  have d : ∀ x, D x := fun x => within _ _ _ p (replace a b c x p e)
  have seed : C c c c :=
    replace _ _ _ _ (d c) (sym.swap _ _ _ (replace a b c c p e))
  refine ⟨d,fun x y z => ?_⟩
  have s := sym.repeatType c z (replace c c c z (d c) seed)
  exact replace _ _ _ _ (d x) (sym.swap _ _ _ (replace c c z x (d c) s))

theorem block (sym : Rule C)
    (within : ∀ a b c, D a → C a b c → D b)
    (pair : ∃ a b c, D a ∧ C a b c)
    (nontrivial : ¬∀ a b c, C a b c) :
    ∃ a b c t, D a ∧ C a b c ∧ ¬C a t c := by
  apply Classical.byContradiction
  intro h
  apply nontrivial
  exact (total sym within pair (fun a b c t p e =>
    Classical.byContradiction fun n => h ⟨a,b,c,t,p,e,n⟩)).2

-- Universal reception with endpoint keys. A record lifts exactly
-- when its untyped pair survives the corresponding peeling operator.
variable {E R : Type}

def shadow (pi : R → E) (S : SetOf R) : SetOf E := fun e => ∃ r, S r ∧ pi r = e

def pull (pi : R → E) (domain : SetOf R) (F : Op E) : Op R :=
  fun S r => domain r ∧ F (shadow pi S) (pi r)

theorem lift {pi : R → E} {domain : SetOf R} {F : Op E} (m : inc F)
    (bounded : ∀ S, sub (F S) (shadow pi domain)) (r : R) :
    gfp (pull pi domain F) r ↔ domain r ∧ gfp F (pi r) := by
  constructor
  · rintro ⟨S,h,p⟩
    refine ⟨(h r p).1,shadow pi S,?_,r,p,rfl⟩
    rintro _ ⟨q,v,rfl⟩
    exact (h q v).2
  rintro ⟨p,S,h,q⟩
  let T : SetOf R := fun x => domain x ∧ S (pi x)
  have le : sub S (shadow pi T) := by
    intro e v
    obtain ⟨a,k,rfl⟩ := bounded _ e (h e v)
    exact ⟨a,⟨k,v⟩,rfl⟩
  exact ⟨T,fun a v => ⟨v.1,m le _ (h _ v.2)⟩,p,q⟩

theorem frozen {pi : R → E} {old post : SetOf R} {F : Op E} (m : inc F)
    (bounded : ∀ S, sub (F S) (shadow pi old))
    (same : shadow pi old = shadow pi post) {r : R} (p : old r) (q : post r) :
    gfp (pull pi old F) r ↔ gfp (pull pi post F) r := by
  have h : ∀ S, sub (F S) (shadow pi post) := by rw [← same]; exact bounded
  exact (lift m bounded r).trans ((and_iff_right p).trans
    ((and_iff_right q).symm.trans (lift m h r).symm))

end PairShadow
