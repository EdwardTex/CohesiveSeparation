import DeltaFamily

/- Pad forbidden sets to uniform size. Each anchor has a private replacement
   which can extend a face, but never a solution containing all anchors. -/
namespace GuardedRank
open DeltaFamily
variable {V : Type} {r : Nat}
inductive Point (V : Type) (r : Nat)
  | base (v : V) | anchor (i : Fin r) | spare (i : Fin r)
open Point
abbrev Edge (V : Type) (r : Nat) := Fin r → Option V
def simple (e : Edge V r) := ∀ i j v, e i = some v → e j = some v → i = j
def inside (e : Edge V r) (S : SetOf V) := ∀ i v, e i = some v → S v
def independent (H : Edge V r → Prop) (S : SetOf V) :=
  ∀ e, H e → ¬inside e S

def uniform (Q : Family (Point V r)) (S : SetOf (Point V r)) :=
  ∀ f : Fin r → Point V r, (∀ i j, f i = f j → i = j) →
    (∀ i, S (f i)) → Q (fun z => ∃ i, f i = z)

def rule (H : Edge V r → Prop) (S : SetOf (Point V r)) :=
  independent H (fun v => S (base v)) ∧ ∀ i, S (anchor i) → ¬S (spare i)
def anchors : SetOf (Point V r) := fun z => ∃ i, z = anchor i
def lift (S : SetOf V) : SetOf (Point V r)
  | base v => S v
  | anchor _ => True
  | spare _ => False
variable {H : Edge V r → Prop} {S : SetOf V} {T : SetOf (Point V r)}

theorem her (H : Edge V r → Prop) : hereditary (uniform (rule H)) :=
  fun _ _ h p f u s => p f u (fun i => h _ (s i))

theorem allowed (p : rule H T) : uniform (rule H) T := by
  intro f _ s
  have t : ∀ z, (∃ i, f i = z) → T z := by
    rintro z ⟨i,rfl⟩
    exact s i
  exact ⟨fun e h a => p.1 e h (fun i v b => t _ (a i v b)),
    fun i a b => p.2 i (t _ a) (t _ b)⟩

def pad (e : Edge V r) (i : Fin r) : Point V r :=
  match e i with
  | some v => base v
  | none => anchor i

theorem decode (w : ∀ e, H e → simple e) (two : 2 ≤ r)
    (p : uniform (rule H) T) (m : sub anchors T) : rule H T := by
  constructor
  · intro e h a
    have inj : ∀ i j, pad e i = pad e j → i = j := by
      intro i j
      unfold pad
      split <;> split <;> intro eq <;> cases eq
      · rename_i _ v h₁ _ h₂
        exact w e h i j v h₁ h₂
      · rfl
    have mem : ∀ i, T (pad e i) := by
      intro i
      unfold pad
      split
      · exact a _ _ (by assumption)
      · exact m _ ⟨_,rfl⟩
    apply (p _ inj mem).1 e h
    intro i v b
    exact ⟨i,by simp [pad,b]⟩
  · intro i _ g
    obtain ⟨j,ne⟩ : ∃ j : Fin r, j ≠ i := by
      by_cases z : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp [z] at this⟩
      · exact ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this; exact z this.symm⟩
    let f : Fin r → Point V r := fun k => if k = j then spare i else anchor k
    have inj : ∀ k l, f k = f l → k = l := by
      intro k l
      simp only [f]
      split <;> split <;> simp_all
    have mem : ∀ k, T (f k) := by
      intro k
      simp only [f]
      split
      · exact g
      · exact m _ ⟨_,rfl⟩
    exact (p f inj mem).2 i ⟨i,by simp [f,Ne.symm ne]⟩ ⟨j,by simp [f]⟩

theorem births (w : ∀ e, H e → simple e) (two : 2 ≤ r) :
    birth (uniform (rule H)) anchors T ↔
      ∃ S, maximal (independent H) S ∧ T = lift S := by
  rw [birthIff]
  constructor
  · rintro ⟨⟨p,c⟩,m⟩
    have d := decode w two p m
    refine ⟨fun v => T (base v),⟨d.1,?_⟩,?_⟩
    · intro B b s v a
      apply c (lift B) (allowed ⟨b,fun _ _ h => h⟩) _ (base v) a
      intro z u
      cases z with
      | base i => exact s _ u
      | anchor => trivial
      | spare i => exact (d.2 i (m _ ⟨_,rfl⟩) u).elim
    · funext z
      cases z with
      | base => rfl
      | anchor i => exact propext ⟨fun _ => trivial,fun _ => m _ ⟨i,rfl⟩⟩
      | spare i => exact propext ⟨d.2 i (m _ ⟨i,rfl⟩),False.elim⟩
  · rintro ⟨S,⟨p,c⟩,rfl⟩
    have m : sub (anchors (r:=r)) (lift S) := by rintro _ ⟨_,rfl⟩; trivial
    refine ⟨⟨allowed ⟨p,fun _ _ h => h⟩,?_⟩,m⟩
    intro B b s z u
    have d := decode w two b (comp m s)
    cases z with
    | base v => exact c _ d.1 (fun i => s (base i)) v u
    | anchor => trivial
    | spare i => exact d.2 i (s (anchor i) trivial) u

theorem unique {A B : SetOf V} (e : lift (r:=r) A = lift B) : A = B :=
  funext fun v => congrFun e (base v)

theorem noLoss (w : ∀ e, H e → simple e) (two : 2 ≤ r) :
    ¬loss (uniform (rule H)) anchors T := by
  intro h
  obtain ⟨m,U,z,b,⟨i,rfl⟩,rfl⟩ := (lossIff (her H)).mp h
  obtain ⟨S,p,rfl⟩ := (births w two).mp b
  let B := put (drop (lift S) (anchor i)) (spare i)
  have q : rule H B := by
    constructor
    · intro e a u
      apply p.1 e a
      intro j v t
      exact ((u j v t).resolve_right (by simp)).1
    · intro j a g
      rcases g with g|g
      · exact g.1
      · cases g
        exact ((a.resolve_right (by simp)).2 rfl)
  have n : ¬sub anchors B := by
    intro a
    exact ((a (anchor i) ⟨i,rfl⟩).resolve_right (by simp)).2 rfl
  exact (m.2 B ⟨allowed q,n⟩ (fun _ a => .inl a) (spare i) (.inr rfl)).1
end GuardedRank
