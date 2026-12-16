import DemandCycle

/- A kernel with arbitrary branches whose only upward demand is one.
   A singleton root is allowed and can have a vacuous internal test. -/
namespace KernelPeel
open Cone
variable {V I : Type}

structure Model (V I : Type) where
  base : V → Prop
  down : V → I → V → Prop
  need : V → I → Nat
  inside : (V → Prop) → V → Prop
  child : ∀ x i y, down x i y → ¬ base y
  height : V → Nat
  depth : V → Nat
  ascend : ∀ x i y, down x i y → depth x < depth y
  decrease : ∀ x i y, down x i y → height y < height x

variable (G : Model V I) {S T : V → Prop} {x y : V}

def demand (S : V → Prop) (x : V) :=
  ∀ i, Many (G.need x i) (fun y => G.down x i y ∧ S y)

def feasible (S : V → Prop) := ∀ x, S x →
  demand G S x ∧ (G.base x → G.inside (fun z => G.base z ∧ S z) x) ∧
    (¬ G.base x → ∃ y i, S y ∧ G.down y i x)

def live (x : V) := ∃ S, feasible G S ∧ S x

structure Ready (R : V → Prop) : Prop where
  exactTest : ∀ x, R x ↔ demand G R x

variable {R : V → Prop}

theorem bounded (r : Ready G R) (h : ∀ x, S x → demand G S x) :
    ∀ x, S x → R x := by
  suffices ∀ n x, G.height x < n → S x → R x from fun x => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x p; omega
  | succ n ih =>
    intro x p s
    apply (r.exactTest x).mpr
    intro i
    apply BlockTools.mono _ (h x s i)
    rintro y ⟨e,q⟩
    have := G.decrease _ _ _ e
    exact ⟨e,ih y (by omega) q⟩

theorem unique (r : Ready G R) (s : Ready G S) : R = S := by
  funext x
  exact propext ⟨bounded G s (fun y => (r.exactTest y).mp) x,
    bounded G r (fun y => (s.exactTest y).mp) x⟩

def retained (R T : V → Prop) :=
  ∀ x, T x → G.base x ∧ R x ∧ G.inside T x

theorem restrictLive (r : Ready G R) (h : feasible G S) :
    retained G R (fun z => G.base z ∧ S z) :=
  fun x p => ⟨p.1,bounded G r (fun y s => (h y s).1) x p.2,(h x p.2).2.1 p.1⟩

inductive Extend (R T : V → Prop) : V → Prop
  | start {x} : T x → Extend R T x
  | next {x y i} : Extend R T x → G.down x i y → R y → Extend R T y

theorem baseBit (h : retained G R T) (x : V) :
    (G.base x ∧ Extend G R T x) ↔ T x := by
  constructor
  · rintro ⟨b,e⟩
    cases e with
    | start t => exact t
    | next _ d _ => exact (G.child _ _ _ d b).elim
  · intro t
    exact ⟨(h x t).1,.start t⟩

theorem lift (r : Ready G R) (h : retained G R T) : feasible G (Extend G R T) := by
  intro x e
  have q : R x := by
    cases e with
    | start t => exact (h _ t).2.1
    | next _ _ s => exact s
  refine ⟨fun i => BlockTools.mono (fun y a => ⟨a.1,.next e a.1 a.2⟩)
    ((r.exactTest x).mp q i),?_,?_⟩
  · intro b
    have eq : (fun z => G.base z ∧ Extend G R T z) = T :=
      funext (fun z => propext (baseBit G h z))
    rw [eq]
    exact (h x ((baseBit G h x).mp ⟨b,e⟩)).2.2
  · intro b
    cases e with
    | start t => exact (b (h _ t).1).elim
    | next e d _ => exact ⟨_,_,e,d⟩

theorem kernel (r : Ready G R) (b : G.base x) :
    live G x ↔ ∃ T, retained G R T ∧ T x := by
  constructor
  · rintro ⟨S,h,p⟩
    exact ⟨_,restrictLive G r h,b,p⟩
  · rintro ⟨T,h,p⟩
    exact ⟨_,lift G r h,.start p⟩

theorem complete (r : Ready G R) (h : feasible G S) :
    ∀ x, S x → Extend G R (fun z => G.base z ∧ S z) x := by
  suffices ∀ n x, G.depth x < n → S x → Extend G R (fun z => G.base z ∧ S z) x from
    fun x => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x p; omega
  | succ n ih =>
    intro x p s
    by_cases b : G.base x
    · exact .start ⟨b,s⟩
    obtain ⟨y,i,a,d⟩ := (h x s).2.2 b
    have := G.ascend _ _ _ d
    exact .next (ih y (by omega) a) d (bounded G r (fun z t => (h z t).1) x s)

theorem rebuild (r : Ready G R) (b : ¬ G.base x) :
    live G x ↔ R x ∧ ∃ y i, live G y ∧ G.down y i x := by
  constructor
  · rintro ⟨S,h,p⟩
    obtain ⟨y,i,a,d⟩ := (h x p).2.2 b
    exact ⟨bounded G r (fun z s => (h z s).1) x p,y,i,⟨S,h,a⟩,d⟩
  · rintro ⟨q,y,i,⟨S,h,p⟩,d⟩
    exact ⟨_,lift G r (restrictLive G r h),.next (complete G r h y p) d q⟩

end KernelPeel
