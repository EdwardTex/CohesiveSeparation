import Std

namespace ChainDepth

class Board (X : Type) where
  test : (X → Bool) → Prop
  fixed : ∀ b, test (fun _ => b)

export Board (test fixed)

variable {X Y Z : Type} [Board X] [Board Y] [Board Z]

instance : Board Bool where
  test q := q = id ∨ ∃ b, q = fun _ => b
  fixed b := Or.inr ⟨b,rfl⟩

instance : Board (X × Y) where
  test q := (∃ u, test u ∧ q = fun z => u z.1) ∨ (∃ v, test v ∧ q = fun z => v z.2)
  fixed b := Or.inl ⟨_,fixed (X := X) b,rfl⟩

def mapQ (f : X → Y) := ∀ q : Y → Bool, test q → test (fun x => q (f x))

theorem ident : mapQ (fun x : X => x) := fun _ p => p
theorem constQ (y : Y) : mapQ (fun _ : X => y) := fun q _ => fixed (q y)
theorem fstQ : mapQ (fun z : X × Y => z.1) := fun q p => Or.inl ⟨q,p,rfl⟩
theorem sndQ : mapQ (fun z : X × Y => z.2) := fun q p => Or.inr ⟨q,p,rfl⟩
theorem compQ {f : X → Y} {g : Y → Z} (u : mapQ f) (v : mapQ g) :
    mapQ (fun x => g (f x)) := fun q p => u _ (v q p)
theorem pairQ {f : X → Y} {g : X → Z} (u : mapQ f) (v : mapQ g) :
    mapQ (fun x => (f x,g x)) := by
  rintro _ (⟨q,p,rfl⟩|⟨q,p,rfl⟩)
  · exact u q p
  exact v q p

theorem bit : test (fun x : Bool => x) := Or.inl rfl

def plan (f : X → Bool) : Nat → (X → Prop) → Prop
  | 0, S => ∃ b, ∀ x, S x → f x = b
  | n+1, S => ∃ q, test q ∧ ∀ b, plan f n (fun x => S x ∧ q x = b)

def allX (_ : X) := True
def easy (f : X → Bool) (n : Nat) := plan f n allX
def hard (f : X → Bool) (d : Nat) := ∀ n, easy f n → d ≤ n

variable {S T : X → Prop} {f : X → Bool} {g : Y → Bool} {n k d : Nat}

theorem restrictPlan {U : Y → Prop} (p : plan g n U) {m : X → Y} (a : mapQ m)
    (s : ∀ x, S x → U (m x)) (e : ∀ x, S x → f x = g (m x)) : plan f n S := by
  induction n generalizing S U with
  | zero =>
    obtain ⟨b,h⟩ := p
    exact ⟨b,fun x u => (e x u).trans (h _ (s x u))⟩
  | succ n ih =>
    obtain ⟨q,l,h⟩ := p
    exact ⟨_,a q l,fun b => ih (h b) (fun x u => ⟨s x u.1,u.2⟩) (fun x u => e x u.1)⟩

theorem pad (p : plan f n S) (le : n ≤ k) : plan f k S := by
  induction le with
  | refl => exact p
  | step _ ih =>
    exact ⟨_,fixed false,fun _ => restrictPlan ih ident (fun _ m => m.1) (fun _ _ => rfl)⟩

theorem padE (p : easy f n) (le : n ≤ k) : easy f k := pad p le

theorem flat (b : Bool) (n : Nat) : easy (fun _ : X => b) n :=
  pad (n := 0) ⟨b,fun _ _ => rfl⟩ (Nat.zero_le _)

theorem ask {q : X → Bool} (t : test q) {h : Bool → X → Bool}
    (children : ∀ b, easy (h b) n) (eq : ∀ x, f x = h (q x) x) : easy f (n+1) :=
  ⟨q,t,fun b => restrictPlan (children b) ident (fun _ _ => trivial)
    (fun x m => by rw [eq x,m.2])⟩

theorem liftE (p : easy g n) {m : X → Y} (a : mapQ m)
    (e : ∀ x, f x = g (m x)) : easy f n :=
  restrictPlan p a (fun _ _ => trivial) (fun x _ => e x)

theorem lower (h : hard f d) {m : X → Y} (a : mapQ m)
    (e : ∀ x, g (m x) = f x) : hard g d :=
  fun n p => h n (liftE p a (fun x => (e x).symm))

theorem both (p : ∀ n, plan f n S → d+1 ≤ n) (b : Bool) : ∃ x, S x ∧ f x = b := by
  apply Classical.byContradiction
  intro miss
  have no := p 0 ⟨!b,fun x m => by
    have ne : f x ≠ b := fun e => miss ⟨x,m,e⟩
    cases b <;> cases e : f x <;> simp_all⟩
  omega

theorem costs (t : ∀ q, test q → ∀ n, (∀ b, plan f n (fun x => allX x ∧ q x = b)) →
    d ≤ n) (pos : 0 < d) : hard f (d+1) := by
  intro n p
  cases n with
  | zero =>
    have m := t _ (fixed false) 0 (fun _ =>
      restrictPlan p ident (fun _ h => h.1) (fun _ _ => rfl))
    omega
  | succ n =>
    obtain ⟨q,l,h⟩ := p
    exact Nat.succ_le_succ (t q l n h)

theorem wasted {q : Y → Bool} (p : ∀ b, plan g n (fun x => allX x ∧ q x = b))
    {m : X → Y} (a : mapQ m) (e : ∀ x, g (m x) = f x) {b : Bool}
    (v : ∀ x, q (m x) = b) (h : hard f d) : d ≤ n :=
  h n (restrictPlan (p b) a (fun x _ => ⟨trivial,v x⟩) (fun x _ => (e x).symm))

theorem one : hard (fun x : Bool => x) 1 := by
  rintro (_|n) p
  · obtain ⟨b,s⟩ := p
    exact Bool.false_ne_true ((s false trivial).trans (s true trivial).symm) |>.elim
  omega

theorem read : easy (fun x : Bool => x) 1 :=
  ⟨_,bit,fun b => ⟨b,fun _ m => m.2⟩⟩

-- Disjoint nonconstant AND and OR have additive worst-case depth.
def op (pol x y : Bool) := if pol then x || y else x && y

theorem descend (p : ∀ n, plan f n S → k+2 ≤ n) {q} (t : test q) :
    ∃ b, ∀ n, plan f n (fun x => S x ∧ q x = b) → k+1 ≤ n := by
  apply Classical.byContradiction
  intro miss
  have h : ∀ b, plan f k (fun x => S x ∧ q x = b) := by
    intro b
    apply Classical.byContradiction
    intro no
    exact miss ⟨b,fun n s => Nat.le_of_not_lt (fun l => no (pad s (by omega)))⟩
  have := p (k+1) ⟨q,t,h⟩
  omega

theorem sumAux (pol : Bool) {A : X → Prop} {B : Y → Prop} (a b : Nat)
    (l : ∀ k, plan f k A → a+1 ≤ k) (r : ∀ k, plan g k B → b+1 ≤ k)
    (p : plan (fun z : X × Y => op pol (f z.1) (g z.2)) n (fun z => A z.1 ∧ B z.2)) :
    a+1+(b+1) ≤ n := by
  induction n generalizing a b A B with
  | zero =>
    obtain ⟨v,h⟩ := p
    obtain ⟨x,u,s⟩ := both l (!v)
    obtain ⟨y,w,t⟩ := both r (!v)
    have e := h (x,y) ⟨u,w⟩
    simp [s,t,op] at e
  | succ n ih =>
    obtain ⟨q,t,h⟩ := p
    rcases t with ⟨u,v,rfl⟩|⟨u,v,rfl⟩
    · cases a with
      | zero =>
        obtain ⟨x,c,e⟩ := both l (!pol)
        have p' := r n (restrictPlan (h (u x)) (pairQ (constQ x) ident)
          (fun _ m => ⟨⟨c,m⟩,rfl⟩) (fun _ _ => by cases pol <;> simp [op,e]))
        omega
      | succ a =>
        obtain ⟨w,z⟩ := descend l v
        have p' := ih a b z r (restrictPlan (h w) ident
          (fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩) (fun _ _ => rfl))
        omega
    · cases b with
      | zero =>
        obtain ⟨y,c,e⟩ := both r (!pol)
        have p' := l n (restrictPlan (h (u y)) (pairQ ident (constQ y))
          (fun _ m => ⟨⟨m,c⟩,rfl⟩) (fun _ _ => by cases pol <;> simp [op,e]))
        omega
      | succ b =>
        obtain ⟨w,z⟩ := descend r v
        have p' := ih a b l z (restrictPlan (h w) ident
          (fun _ m => ⟨⟨m.1,m.2.1⟩,m.2.2⟩) (fun _ _ => rfl))
        omega

theorem sum (pol : Bool) {a b : Nat} (l : hard f (a+1)) (r : hard g (b+1)) :
    hard (fun z : X × Y => op pol (f z.1) (g z.2)) (a+1+(b+1)) := by
  intro n p
  exact sumAux pol a b l r (restrictPlan p ident (fun _ _ => trivial) (fun _ _ => rfl))

theorem prefixBit (pol : Bool) {d : Nat} (h : hard f (d+1)) :
    hard (fun z : Bool × X => op pol z.1 (f z.2)) (d+2) := by
  rw [show d+2 = 0+1+(d+1) by omega]
  exact sum pol one h

end ChainDepth
