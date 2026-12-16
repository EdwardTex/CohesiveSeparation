import CauseTable
namespace StarPattern
open CauseTable
variable {I W : Type} {C T Q : List I → Prop} {B : List I}

def hits (B : List I) (P : List I → Prop) := ∃ S, S ⊆ B ∧ P S

theorem allOn (c : Pos C) (t : Pos T) (q : Pos Q) :
    hits B (fun S => C S ∧ T S ∧ Q S) ↔ C B ∧ T B ∧ Q B := by
  constructor
  · rintro ⟨S,b,u,v,w⟩
    exact ⟨c b u,t b v,q b w⟩
  · exact fun h => ⟨B,List.Subset.refl B,h⟩

theorem frozenSmall (c : Pos C) (t : Pos T) {k : Nat} (q : Enough Q B k) :
    hits B (fun S => ¬C S ∧ ¬T S ∧ Q S) ↔
    hits B (fun S => S.length ≤ k ∧ ¬C S ∧ ¬T S ∧ Q S) := by
  constructor
  · rintro ⟨S,b,u,v,w⟩
    obtain ⟨Y,d,n,a⟩ := q S b w
    exact ⟨Y,List.Subset.trans d b,n,fun h => u (c d h),fun h => v (t d h),a⟩
  · rintro ⟨S,b,_,u,v,w⟩
    exact ⟨S,b,u,v,w⟩

-- Paired literal flags are the *logical* switches, distinct from the
-- two physical edges owned by one switch.
def covers (S : I → Bool → Prop) := ∀ i, ∃ b, S i b
def conflict (S : I → Bool → Prop) := ∃ i, S i true ∧ S i false
def code (a : I → Bool) (i : I) (b : Bool) := a i = b
def inside (S : I → Bool → Prop) (a : I → Bool) := ∀ i, S i (a i)

theorem unique {S : I → Bool → Prop} (c : covers S) (n : ¬conflict S) :
    ∃ a, S = code a := by
  let a := fun i => Classical.choose (c i)
  refine ⟨a,?_⟩
  funext i b
  have e : S i (a i) := Classical.choose_spec (c i)
  apply propext
  change S i b ↔ a i = b
  constructor
  · intro u
    cases h : a i <;> cases b <;> try rfl
    · rw [h] at e
      exact (n ⟨i,u,e⟩).elim
    · rw [h] at e
      exact (n ⟨i,e,u⟩).elim
  · exact fun d => d ▸ e

theorem sat (check : (I → Bool → Prop) → Prop) :
    (∃ S, covers S ∧ check S ∧ ¬conflict S) ↔ ∃ a, check (code a) := by
  constructor
  · rintro ⟨S,c,t,n⟩
    obtain ⟨a,rfl⟩ := unique c n
    exact ⟨a,t⟩
  · rintro ⟨a,t⟩
    refine ⟨code a,fun i => ⟨a i,rfl⟩,t,?_⟩
    rintro ⟨i,l,r⟩
    exact Bool.noConfusion (Eq.trans (Eq.symm l) r)

def bad (R : (I → Bool) → W → Prop) (S : I → Bool → Prop) :=
  ∃ a, inside S a ∧ ∃ w, ¬R a w

theorem quantified (R : (I → Bool) → W → Prop) :
    (∃ S, covers S ∧ ¬bad R S) ↔ ∃ a, ∀ w, R a w := by
  constructor
  · rintro ⟨S,c,n⟩
    refine ⟨fun i => Classical.choose (c i),fun w => ?_⟩
    exact Classical.byContradiction fun h =>
      n ⟨_,fun i => Classical.choose_spec (c i),w,h⟩
  · rintro ⟨a,t⟩
    refine ⟨code a,fun i => ⟨a i,rfl⟩,?_⟩
    rintro ⟨b,m,w,h⟩
    have e : a = b := funext m
    exact h (e ▸ t w)

end StarPattern
