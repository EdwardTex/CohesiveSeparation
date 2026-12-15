import Incidence

/- An object has several demands. Distinct keys count once even when
   several witnesses certify the same key. -/
namespace Keyed
open DeltaFamily Cone
variable {A I K W : Type}

structure Graph (A I K W : Type) where
  obj : SetOf A
  asks : A → I → Prop
  need : A → I → Nat
  rule : A → I → K → W → Prop
  dep : W → SetOf A

variable {G H : Graph A I K W} {S T B : SetOf A} {x : A}

def step (G : Graph A I K W) (S : SetOf A) (x : A) :=
  G.obj x ∧ ∀ i, G.asks x i →
    Many (G.need x i) (fun k => ∃ w, G.rule x i k w ∧ sub (G.dep w) S)

theorem mono (G : Graph A I K W) (h : sub S T) : sub (step G S) (step G T) :=
  fun _ p => ⟨p.1,fun i a => BlockTools.mono
    (fun _ q => q.elim fun w u => ⟨w,u.1,comp u.2 h⟩) (p.2 i a)⟩

def live (G : Graph A I K W) (x : A) := ∃ S, sub S (step G S) ∧ S x

theorem greatest : sub (live G) (step G (live G)) := by
  rintro x ⟨S,h,m⟩
  exact mono G (fun y p => ⟨S,h,p⟩) x (h _ m)

theorem fixed : step G (live G) = live G :=
  antisym (fun _ p => ⟨_,mono G greatest,p⟩) greatest

/-- Freeze the boundary B to a proposed truth assignment T and solve
    the exterior. No local tests are made at pins. -/
def exterior (G : Graph A I K W) (B T : SetOf A) (x : A) :=
  ∃ S : SetOf A, (∀ a, S a → (B a → T a) ∧ (¬B a → step G S a)) ∧ S x

theorem respond (G : Graph A I K W) (B T : SetOf A) :
    ∀ a, exterior G B T a → (B a → T a) ∧ (¬B a → step G (exterior G B T) a) := by
  rintro a ⟨S,h,m⟩
  exact ⟨(h a m).1,fun n => mono G (fun y p => ⟨S,h,p⟩) a ((h a m).2 n)⟩

def valid (G : Graph A I K W) (B T : SetOf A) :=
  sub T B ∧ sub T (step G (exterior G B T))

theorem realize (u : valid G B T) : sub (exterior G B T) (live G) := by
  intro x p
  refine ⟨_,?_,p⟩
  intro a m
  by_cases b : B a
  · exact u.2 _ ((respond _ _ _ a m).1 b)
  exact (respond _ _ _ a m).2 b

theorem pins (u : valid G B T) : sub T (live G) :=
  fun x m => realize u x ⟨T,fun a p => ⟨fun _ => p,fun n => (n (u.1 a p)).elim⟩,m⟩

theorem recover (G : Graph A I K W) (B : SetOf A) :
    valid G B (fun a => B a ∧ live G a) ∧
    exterior G B (fun a => B a ∧ live G a) = live G := by
  have h : sub (live G) (exterior G B (fun a => B a ∧ live G a)) :=
    fun _ p => ⟨live G,fun _ m => ⟨fun b => ⟨b,m⟩,fun _ => greatest _ m⟩,p⟩
  have u : valid G B (fun a => B a ∧ live G a) :=
    ⟨fun _ p => p.1,fun _ p => mono G h _ (greatest _ p.2)⟩
  exact ⟨u,antisym (realize u) h⟩

/-- Arbitrary mixtures of deleted and inserted rules. -/
theorem comparison (same : ∀ a, ¬B a → ∀ S, step G S a → step H S a) :
    sub (live G) (live H) ↔ ∀ a, B a → live G a → live H a := by
  refine ⟨fun h a _ => h a,fun onB x p => ?_⟩
  let U := fun y => live G y ∨ live H y
  have right : sub (live H) (step H U) :=
    comp greatest (mono H (fun _ q => Or.inr q))
  refine ⟨U,?_,.inl p⟩
  rintro a (m|m)
  · by_cases b : B a
    · exact right _ (onB _ b m)
    exact mono H (fun _ q => Or.inl q) a (same a b _ (greatest _ m))
  exact right _ m

theorem boundary (same : ∀ a, ¬B a → ∀ S, step G S a ↔ step H S a) :
    live G = live H ↔ ∀ a, B a → (live G a ↔ live H a) := by
  constructor
  · intro e; rw [e]; exact fun _ _ => Iff.rfl
  intro h
  exact antisym ((comparison (B:=B) (fun a b S => (same a b S).mp)).mpr
    (fun a b => (h a b).mp)) ((comparison (B:=B) (fun a b S => (same a b S).mpr)).mpr
    (fun a b => (h a b).mpr))

/-- Ordinary single-demand incidence uses the witness itself as the key. -/
def plain (g : Incidence.Graph A W) (k : Nat) : Graph A Unit W W :=
  ⟨g.obj,fun _ _ => True,fun _ _ => k,fun a _ z w => z = w ∧ g.wit w ∧ g.edge a w,
    fun w y => g.edge y w⟩

theorem project (g : Incidence.Graph A W) (k : Nat) :
    live (plain g k) = Incidence.live g k := by
  apply antisym
  · rintro a ⟨S,h,m⟩
    refine ⟨S,fun y p => ⟨(h y p).1,BlockTools.mono ?_ ((h y p).2 () trivial)⟩,m⟩
    rintro z ⟨w,⟨e,u,v⟩,d⟩
    subst z
    exact ⟨u,v,d⟩
  rintro a ⟨S,h,m⟩
  exact ⟨S,fun y p => ⟨(h y p).1,fun _ _ => BlockTools.mono
    (fun w q => ⟨w,⟨rfl,q.1,q.2.1⟩,q.2.2⟩) (h y p).2⟩,m⟩

/-- Guard every recursive variable by the same output. None is the
    output gate, the other coordinates are the original objects. -/
def guarded (G : Graph A I K W) (goal : A) (enabled : Prop)
    (U : SetOf (Option A)) : SetOf (Option A)
  | none => enabled ∧ U (some goal)
  | some a => U none ∧ step G (fun x => U (some x)) a

def run (G : Graph A I K W) (goal : A) (enabled : Prop) (z : Option A) :=
  ∃ U, sub U (guarded G goal enabled U) ∧ U z

theorem guardExact (G : Graph A I K W) (goal : A) (enabled : Prop) (z : Option A) :
    run G goal enabled z ↔ enabled ∧ live G goal ∧ ∀ a, z = some a → live G a := by
  constructor
  · rintro ⟨U,h,m⟩
    have q : U none := by
      cases z with
      | none => exact m
      | some a => exact (h _ m).1
    have l : ∀ a, U (some a) → live G a :=
      fun _ p => ⟨fun y => U (some y),fun _ t => (h _ t).2,p⟩
    exact ⟨(h _ q).1,l _ (h _ q).2,fun a e => l a (e ▸ m)⟩
  rintro ⟨b,p,u⟩
  let U : SetOf (Option A) := fun v => ∀ a, v = some a → live G a
  refine ⟨U,?_,u⟩
  rintro (_|a) m
  · exact ⟨b,fun _ e => Option.some.inj e ▸ p⟩
  exact ⟨fun _ e => (nomatch e),mono G (T:=fun a => U (some a))
    (fun _ t _ e => Option.some.inj e ▸ t) a (greatest _ (m a rfl))⟩
end Keyed
