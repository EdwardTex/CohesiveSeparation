import Cone
namespace ButterflyCone
open Cone SilentCore Layers
variable {V : Type} {k : Nat} {A : Dig V}

abbrev Row (V : Type) := V × Option V
abbrev Col (V : Type) (k : Nat) := Sum V (Bool × Fin k)
abbrev Matrix (V : Type) (k : Nat) := Option (Row V) → Col V k → Prop

def base (A : Dig V) (x y : V) := A x y ∨ A y x
def Oriented (A : Dig V) := ∀ x y, A x y → ¬ A y x
def inc (A : Dig V) (r : Row V) (x : V) :=
  r.1 = x ∨ (r.2 = some x ∧ A r.1 x)
def host (k : Nat) (A : Dig V) (S : V → Prop) : Matrix V k
  | none, .inl x => S x
  | none, .inr _ => False
  | some r, .inl x => inc A r x
  | some _, .inr _ => True

def fly (D : Matrix V k) (r : Option (Row V)) (c : Col V k)
    (p : Option (Row V) × Col V k) :=
  r ≠ p.1 ∧ c ≠ p.2 ∧ D r p.2 ∧ D p.1 c ∧ D p.1 p.2
def step (D : Matrix V k) : Matrix V k := fun r c => D r c ∧ Many k (fly D r c)

theorem pair {x y : V} {r : Row V} (ne : x ≠ y)
    (p : inc A r x) (q : inc A r y) :
    (r = (x,some y) ∧ A x y) ∨ (r = (y,some x) ∧ A y x) := by
  rcases r with ⟨a,b⟩
  simp [inc] at *
  grind

theorem spoke (o : Oriented A) (S : V → Prop) (x : V) :
    Many k (fly (host k A S) none (.inl x)) ↔
    Many k (fun y => S y ∧ base A x y) := by
  let R := fun p : Option (Row V) × Col V k => fun y : V =>
    p.2 = .inl y ∧ ((p.1 = some (x,some y) ∧ A x y) ∨ (p.1 = some (y,some x) ∧ A y x))
  constructor
  · apply mapMany R
    · rintro ⟨_|r,y⟩ ⟨ne,d,s,p,q⟩
      · exact False.elim (ne rfl)
      cases y with
      | inr => exact False.elim s
      | inl y =>
        have m := pair (A:=A) (x:=x) (y:=y) (r:=r)
          (fun e => d (congrArg Sum.inl e)) p q
        refine ⟨y,⟨s,?_⟩,rfl,?_⟩
        · exact m.imp And.right And.right
        · simpa using m
    · rintro ⟨p,c⟩ ⟨q,d⟩ y
      simp only [R,Prod.mk.injEq]
      have h := o x y
      grind
  · apply mapMany (fun y p => R p y)
    · rintro y ⟨s,a|a⟩
      · have ne : x ≠ y := by rintro rfl; exact o _ _ a a
        exact ⟨(some (x,some y),.inl y),by simp [fly,host,inc,ne,s,a,R]⟩
      · have ne : x ≠ y := by rintro rfl; exact o _ _ a a
        exact ⟨(some (y,some x),.inl y),by simp [fly,host,inc,ne,s,a,R]⟩
    · exact fun _ _ _ p q => Sum.inl.inj (p.1.symm.trans q.1)

def tag : Col V k → Bool
  | .inl _ => false
  | .inr a => a.1

theorem permanent (S : V → Prop) (r : Row V) (c : Col V k)
    (h : host k A S (some r) c) :
    Many k (fly (host k A S) (some r) c) := by
  obtain ⟨x,p⟩ : ∃ x, ∀ b, host k A S (some (x,b)) c := by
    cases c with
    | inl x => exact ⟨x,fun _ => Or.inl rfl⟩
    | inr => exact ⟨r.1,fun _ => trivial⟩
  obtain ⟨b,ne⟩ : ∃ b, r ≠ (x,b) := by
    cases e : r.2 with
    | none => exact ⟨some x,fun d => by simp [d] at e⟩
    | some => exact ⟨none,fun d => by simp [d] at e⟩
  refine ⟨fun i => (some (x,b),.inr (!(tag c),i)),fun i =>
    ⟨fun e => ne (Option.some.inj e),?_,trivial,p b,trivial⟩,by simp⟩
  cases c with
  | inl => simp
  | inr a => cases a with | mk b i => cases b <;> simp [tag]

theorem commute (o : Oriented A) (S : V → Prop) (k : Nat) :
    step (host k A S) = host k A (peel (base A) k S) := by
  funext r c
  cases r with
  | none =>
    cases c with
    | inl x => exact propext (and_congr_right fun _ => spoke o S x)
    | inr => simp [step,host]
  | some r =>
    exact propext ⟨fun h => by cases c <;> exact h.1,
      fun h => by
        have p : host k A S (some r) c := by cases c <;> exact h
        exact ⟨p,permanent S r c p⟩⟩

theorem exact (o : Oriented A) (S : V → Prop) (k n : Nat) :
    rounds step (host k A S) n = host k A (rounds (peel (base A) k) S n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds,ih,commute o,rounds]

theorem edit {B : Dig V} (a : Oriented A) (b : Oriented B)
    (S : V → Prop) (k : Nat) (r : Option (Row V)) (c : Col V k) :
    (¬ (host k A S r c ↔ host k B S r c)) ↔
    ∃ x y, r = some (x,some y) ∧ c = .inl y ∧ ¬ (A x y ↔ B x y) := by
  constructor
  · intro h
    rcases r with _|⟨x,_|y⟩ <;> cases c with
    | inr => simp [host] at h
    | inl z =>
      simp [host,inc] at h <;> exact ⟨x,y,rfl,by grind,by grind⟩
  · rintro ⟨x,y,rfl,rfl,d⟩
    have ne : x ≠ y := by
      rintro rfl
      exact d ⟨fun p => (a _ _ p p).elim,fun p => (b _ _ p p).elim⟩
    simpa [host,inc,ne] using d

def member (F : Matrix V k) (x : V) :=
  ∃ D : Matrix V k, D none (.inl x) ∧ (∀ r c, D r c → F r c) ∧
    ∀ r c, D r c → step D r c

theorem membership (o : Oriented A) (k : Nat) (x : V) :
    member (host k A (fun _ => True)) x ↔ coreAt (base A) k x := by
  constructor
  · rintro ⟨D,p,sub,h⟩
    let S := fun y => D none (.inl y)
    have incl : ∀ r c, D r c → host k A S r c := by
      rintro (_|r) (y|b) m
      · exact m
      all_goals exact sub _ _ m
    refine ⟨S,p,fun y q => ⟨q,(spoke o S y).mp ?_⟩⟩
    obtain ⟨f,w,d⟩ := (h none (.inl y) q).2
    refine ⟨f,fun i => ?_,d⟩
    obtain ⟨l,r,t,u,z⟩ := w i
    exact ⟨l,r,incl _ _ t,incl _ _ u,incl _ _ z⟩
  · rintro ⟨S,p,h⟩
    refine ⟨host k A S,p,?_,?_⟩
    · rintro (_|r) (y|b) <;> simp [host]
    · rw [commute o]
      rintro (_|r) (y|b) <;> simp [host] <;> apply h

end ButterflyCone
