import FaceMass
import FrozenSpectrum

/- A common deletion order for every extension count. The useful
   interface is a bound on the marked vertices away from the tip. -/
namespace PathPeel
open DeltaFamily FaceCount FaceSlice FaceMass FrozenSpectrum
open Mass (num)
variable {V I : Type} {D : List V} {Ω : List (SetOf V)}
  {P S : Family V} {d H i : Nat} {X W A : SetOf V} {k : I → Nat}

def obj (P : Family V) (D : List V) (d : Nat) (X : SetOf V) := P X ∧ num D X = d

def ext (P : Family V) (D : List V) (d : Nat) (S : Family V)
    (X : SetOf V) (i : Nat) (E : SetOf V) :=
  num D E = i ∧ FaceLink.away X E ∧ P (union X E) ∧
  ∀ Y, sub Y (union X E) → num D Y = d → S Y

noncomputable def system (P : Family V) (D : List V) (Ω : List (SetOf V)) (d : Nat)
    (k : I → Nat) : System (SetOf V) I where
  obj := obj P D d
  score S X j := num Ω (ext P D d S X (k j))
  up _ _ h _ _ := Mass.mono Ω (fun _ _ a =>
    ⟨a.1,a.2.1,a.2.2.1,fun _ m n => h _ (a.2.2.2 _ m n)⟩)

def cap (H d : Nat) (k : I → Nat) : Profile I := fun j => bin (H-d) (k j)

theorem inside (h : hereditary P) (good : P A) (a : sub X A) (_x : num D X = d)
    (E) (p : layer D (rest A X) i E) : ext P D d (obj P D d) X i E := by
  have inc : sub (union X E) A := fun y q => q.elim (a y) (fun e => (p.1 _ e).1)
  exact ⟨p.2,fun _ u => (p.1 _ u).2,h _ _ inc good,
    fun _ u n => ⟨h _ _ (comp u inc) good,n⟩⟩

theorem bottom (g : Ground D) (o : Ground Ω) (h : hereditary P)
    (full : ∀ X, obj P D d X → ∃ A, P A ∧ sub X A ∧ num D A = H)
    (x : obj P D d X) :
    below (cap H d k) ((system P D Ω d k).score (obj P D d) X) := by
  intro j
  obtain ⟨A,p,a,n⟩ := full X x
  have sz := splitSize D a
  have eq : H-d = num D (rest A X) := by rw [← n,sz,x.2]; omega
  change bin (H-d) _ ≤ num Ω _
  rw [eq,← cells g o]
  exact Mass.mono _ (fun E _ e => inside h p a x.2 E e)

def marks (M X : SetOf V) := fun a => X a ∧ M a

-- A chain W is determined up to choices at marked positions by
-- its highest depth. All unmarked additions lie in one small envelope.
structure Paths (P : Family V) (D : List V) (H d : Nat) where
  M : SetOf V
  depth : SetOf V → Nat
  bound : ∀ X, P X → depth X ≤ H
  rises : ∀ X W, sub X W → P W → depth X ≤ depth W
  key : ∀ W, P W → d ≤ num D W →
    ∃ B, sub B W ∧ num D B ≤ d ∧ sub (marks M W) B ∧
      ∀ Y, sub B Y → sub Y W → depth Y = depth W
  envelope : ∀ X, obj P D d X → ∃ A, sub X A ∧ num D A ≤ H ∧
    ∀ W, sub X W → P W → depth W = depth X → ∀ y, W y → ¬M y → A y

variable (t : Paths P D H d)

noncomputable def priority (X : SetOf V) :=
  (H-t.depth X)*(d+1) + (d-num D (marks t.M X))

theorem marksBound {M : SetOf V} (x : num D X = d) : num D (marks M X) ≤ d :=
  Nat.le_trans (Mass.mono D (P:=marks M X) (Q:=X) (fun _ _ a => a.1)) (Nat.le_of_eq x)

theorem compare (x : obj P D d X) {Y : SetOf V} (y : obj P D d Y)
    (earlier : priority t X ≤ priority t Y) (h : t.depth X ≤ t.depth Y) :
    t.depth Y = t.depth X ∧ num D (marks t.M Y) ≤ num D (marks t.M X) := by
  unfold priority at earlier
  have eq : t.depth Y = t.depth X := by
    have l := t.bound Y y.1
    apply Classical.byContradiction
    intro n
    have a := Nat.mul_le_mul_right (d+1)
      (show H-t.depth Y+1 ≤ H-t.depth X by omega)
    rw [Nat.succ_mul] at a
    omega
  rw [eq] at earlier
  have := marksBound (M:=t.M) x.2
  have := marksBound (M:=t.M) y.2
  exact ⟨eq,by omega⟩

theorem restrict (g : Ground D) (x : obj P D d X)
    (a : sub X W) (w : P W)
    (act : ∀ Y, sub Y W → num D Y = d → obj P D d Y ∧ priority t X ≤ priority t Y) :
    t.depth W = t.depth X ∧ sub (marks t.M W) X := by
  have n : d ≤ num D W := x.2 ▸ Mass.mono D (fun _ _ => a _)
  obtain ⟨B,b,c,m,z⟩ := t.key W w n
  obtain ⟨Y,u,i,l⟩ := fill g b c n
  obtain ⟨y,e⟩ := act Y i l
  have a1 := z Y u i
  have a2 := t.rises X W a w
  have cp := compare t x y e (by omega)
  refine ⟨by omega,fun v r => ?_⟩
  apply Classical.byContradiction
  intro no
  have inc : sub (marks t.M X) (marks t.M Y) :=
    fun v h => ⟨u v (m v ⟨a v h.1,h.2⟩),h.2⟩
  have sm := Mass.strict (P:=marks t.M X) (Q:=marks t.M Y) (g.all v)
    ⟨u v (m v r),r.2⟩ (fun h => no h.1) (fun _ _ => inc _)
  exact Nat.not_lt.mpr cp.2 sm

theorem peel (g : Ground D) (o : Ground Ω) :
    order (system P D Ω d k) (fun _ => True) (priority t) (cap H d k) := by
  intro X x _ j
  change obj P D d X at x
  obtain ⟨A,a,b,h⟩ := t.envelope X x
  have le : num D (rest A X) ≤ H-d := by
    have := splitSize D a
    rw [x.2] at this
    omega
  apply Nat.le_trans _ (FaceSlice.mono (k j) le)
  rw [← cells g o]
  apply Mass.mono
  intro E _ e
  obtain ⟨i,u,w,act⟩ := e
  have r := restrict t g x (W:=union X E) (fun _ p => .inl p) w
    (fun Y l n => ⟨(act Y l n).1,(act Y l n).2 trivial⟩)
  exact ⟨fun y p => ⟨h _ (fun _ z => .inl z) w r.1 y (.inr p)
    (fun m => u y p (r.2 y ⟨.inr p,m⟩)),u y p⟩,i⟩

theorem uniform (t : Paths P D H d) (g : Ground D) (o : Ground Ω) (h : hereditary P)
    (full : ∀ X, obj P D d X → ∃ A, P A ∧ sub X A ∧ num D A = H)
    {test : Profile I → Prop} (up : increasing test) (x : obj P D d X) :
    live (system P D Ω d k) test X ↔ test (cap H d k) :=
  exactProfile (peel t g o) up trivial (S:=obj P D d) x
    (fun _ p => ⟨p,bottom g o h full p⟩)

end PathPeel
