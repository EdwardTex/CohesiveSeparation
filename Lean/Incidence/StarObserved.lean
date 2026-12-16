import StarLevel
import StarSplice

namespace StarObserved
open StarBarrier StarSplice Cone
variable {V : Type} {G H D : V → V → Prop} {a b : V} {S T : V → Prop} {k l : Nat}

-- P depends on initial data and level, and is upward closed in the live
-- vertex set. It can test individual vertices or pairs joined by old edges.
def upward (P : Nat → (V → Prop) → Prop) :=
  ∀ n S T, (∀ v, S v → T v) → P n S → P n T

def hit (P : Nat → (V → Prop) → Prop) (D : V → V → Prop) :=
  ∃ n S, good D n S ∧ P n S

variable {P : Nat → (V → Prop) → Prop}

theorem essential (off : ¬hit P G) (g : good (add G a b) k S) (r : P k S) : S a ∧ S b := by
  apply Classical.byContradiction
  intro bad
  apply off
  refine ⟨k,S,?_,r⟩
  intro v m
  apply BlockTools.mono _ (g v m)
  rintro w ⟨u,e|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨u,e⟩
  · exact (bad ⟨m,u⟩).elim
  · exact (bad ⟨u,m⟩).elim

theorem exclude (up : upward P) (off : ¬hit P D) (r : P k S) :
    ¬good D k (both S T) :=
  fun h => off ⟨k,_,h,up k S _ (fun _ m => Or.inl m) r⟩

-- At unequal levels the higher witness survives edge deletion at the
-- lower level. It supplies both endpoints to the lower witness.
theorem unequal (up : upward P) (s : good (add G a b) k S)
    (t : good (add H a b) l T) (lt : k < l) (p : P k S)
    (g : sub G D) (h : sub H D) (ne : a ≠ b) (r : T a) (w : T b) :
    hit P D := by
  have u : good H k T := StarLevel.drop ne (fun v m => BlockTools.weaken lt (t v m))
  refine ⟨k,both S T,?_,up k S _ (fun _ m => Or.inl m) p⟩
  intro v m
  by_cases d : T v
  · exact BlockTools.mono (fun i z => ⟨Or.inr z.1,h _ _ z.2⟩) (u v d)
  · exact keep s g (Or.resolve_right m d) (fun e => d (e.symm ▸ r)) (fun e => d (e.symm ▸ w))

theorem aligned (up : upward P) (s : good (add G a b) k S) (t : good (add H a b) l T)
    (p : P k S) (q : P l T) (g : sub G D) (h : sub H D) (ne : a ≠ b)
    (offG : ¬hit P G) (offH : ¬hit P H) (off : ¬hit P D) : k = l := by
  have i := essential offG s p
  have j := essential offH t q
  have n : ¬k < l := fun r => off (unequal up s t r p g h ne j.1 j.2)
  have m : ¬l < k := fun r => off (unequal up t s r q h g ne i.1 i.2)
  omega

-- A single timestamp with at most one event per unordered pair.
def atTime (G : V → V → Prop) (k : Nat) (a b : V) :=
  ∃ F : V → V → Prop, F a b ∧ (∀ v w, F v w → G v w) ∧
    (∀ v w, F v w → F w v) ∧ ∀ v w, F v w → Many k (F v)

theorem pair (symm : ∀ v w, G v w → G w v) :
    atTime G k a b ↔ G a b ∧ member G k a ∧ member G k b := by
  constructor
  · rintro ⟨F,m,i,r,d⟩
    let U := fun v => ∃ w, F v w
    have g : good G k U := by
      rintro v ⟨w,l⟩
      exact BlockTools.mono (fun z p => ⟨⟨v,r _ _ p⟩,i _ _ p⟩) (d v w l)
    exact ⟨i _ _ m,⟨U,g,b,m⟩,U,g,a,r _ _ m⟩
  · rintro ⟨e,⟨X,u,x⟩,Y,v,y⟩
    let S := both X Y
    have t : good G k S := union u v
    refine ⟨fun i j => S i ∧ S j ∧ G i j,⟨Or.inl x,Or.inr y,e⟩,fun _ _ m => m.2.2,
      fun i j m => ⟨m.2.1,m.1,symm _ _ m.2.2⟩,?_⟩
    intro i j m
    exact BlockTools.mono (fun _ h => ⟨m.1,h⟩) (t i m.1)

def oldPair (B : V → V → Prop) (k : Nat) (S : V → Prop) :=
  ∃ i j, B i j ∧ S i ∧ S j ∧ ¬atTime B k i j

theorem oldUp (B : V → V → Prop) : upward (oldPair B) := by
  rintro n S T m ⟨i,j,e,u,v,d⟩
  exact ⟨i,j,e,m _ u,m _ v,d⟩

theorem eventHit (symm : ∀ v w, G v w → G w v) {B : V → V → Prop} (b : sub B G) :
    hit (oldPair B) G ↔ ∃ n i j, B i j ∧ atTime G n i j ∧ ¬atTime B n i j := by
  constructor
  · rintro ⟨n,U,g,i,j,e,u,v,d⟩
    exact ⟨n,i,j,e,(pair symm).mpr ⟨b _ _ e,⟨_,g,u⟩,_,g,v⟩,d⟩
  · rintro ⟨n,i,j,e,t,d⟩
    obtain ⟨_,⟨X,g,u⟩,Y,h,v⟩ := (pair symm).mp t
    exact ⟨n,_,union g h,i,j,e,Or.inl u,Or.inr v,d⟩

end StarObserved
