import RankJoin
import SelectorPadding

/- Different blocks may use different failed tests. A colliding pair needs
   at most one counterexample for each remaining candidate test. -/
namespace FiberRank
open DeltaFamily RankJoin
variable {V B J Q : Type} {d : Nat}

structure Model (V B J Q : Type) where
  block : V → B
  test : J → V → Prop
  tag : J → V → Q
  default : Q
  cover : ∀ b, ∃ j, ∀ v, test j v ↔ block v = b

variable (P : Model V B J Q)
def collisions (d : Nat) :=
  ∀ x y, P.block x = P.block y → x ≠ y →
  ∃ L : List J, L.length ≤ d ∧ ∀ j, P.tag j x = P.tag j y → j ∈ L

def accepts (b : B) (j : J) (q : Q) (v : V) :=
  ¬P.test j v ∧ (P.block v = b → P.tag j v = q)
def uniformAt (S : SetOf V) (b : B) :=
  ∃ j q, ∀ v, S v → accepts P b j q v
def face (S : SetOf V) :=
  ∀ x y, S x → S y → P.block x = P.block y → x ≠ y → uniformAt P S (P.block x)
def single (S : SetOf V) :=
  ∀ x y, S x → S y → P.block x = P.block y → x = y
def passes (S : SetOf V) := ∀ j, ∃ v, S v ∧ P.test j v
def solution (S : SetOf V) := single P S ∧ passes P S

abbrev Code (B J Q : Type) := B → J × Q
def box (a : Code B J Q) : SetOf V :=
  fun v => ∀ b, accepts P b (a b).1 (a b).2 v
def dual : Family V := fun E => ∃ a, E = fun v => ¬box P a v

variable {P} {S T : SetOf V}
theorem downward (P : Model V B J Q) : hereditary (face P) := by
  intro S T s h x y hx hy e n
  obtain ⟨j,q,a⟩ := h x y (s x hx) (s y hy) e n
  exact ⟨j,q,fun v hv => a v (s v hv)⟩

theorem obstruction (c : collisions P d) : rank (face P) (d+2) := by
  classical
  intro S h
  apply Classical.byContradiction
  intro no
  apply h
  intro x y hx hy e n
  apply Classical.byContradiction
  intro none
  obtain ⟨L,l,all⟩ := c x y e n
  have fail (j : J) : ∃ v, S v ∧ ¬accepts P (P.block x) j (P.tag j x) v := by
    apply Classical.byContradiction
    intro g
    exact none ⟨j,P.tag j x,fun v hv => Classical.byContradiction fun z => g ⟨v,hv,z⟩⟩
  let f := fun j => Classical.choose (fail j)
  let D := x :: y :: L.map f
  apply no
  refine ⟨D,by simp [D]; omega,?_,?_⟩
  · intro v hv
    simp only [pts,D,List.mem_cons,List.mem_map] at hv
    rcases hv with rfl|rfl|⟨j,_,rfl⟩
    · exact hx
    · exact hy
    exact (Classical.choose_spec (fail j)).1
  intro t
  have a : pts D x := by simp [pts,D]
  have b : pts D y := by simp [pts,D]
  obtain ⟨j,q,w⟩ := t x y a b e n
  have u := (w x a).2 rfl
  have m := all j (u.trans ((w y b).2 e.symm).symm)
  have z := w (f j) (by simp only [pts,D,List.mem_cons,List.mem_map]; exact .inr (.inr ⟨j,m,rfl⟩))
  rw [←u] at z
  exact (Classical.choose_spec (fail j)).2 z

theorem boxes (P : Model V B J Q) (a : Code B J Q) : face P (box P a) :=
  fun x _ _ _ _ _ => ⟨(a (P.block x)).1,(a (P.block x)).2,fun _ h => h _⟩

theorem recover (h : face P S) (n : ¬passes P S) : ∃ a, sub S (box P a) := by
  classical
  have t : ∃ j, ∀ v, S v → ¬P.test j v := by
    apply Classical.byContradiction
    intro g
    exact n fun j => Classical.byContradiction fun y => g ⟨j,fun v u w => y ⟨v,u,w⟩⟩
  obtain ⟨j,hj⟩ := t
  have ex (b : B) : ∃ a : J × Q, ∀ v, S v → accepts P b a.1 a.2 v := by
    by_cases z : ∃ x, S x ∧ P.block x = b
    · obtain ⟨x,hx,rfl⟩ := z
      by_cases dup : ∃ y, S y ∧ P.block x = P.block y ∧ x ≠ y
      · obtain ⟨y,hy,e,ne⟩ := dup
        obtain ⟨u,q,w⟩ := h x y hx hy e ne
        exact ⟨(u,q),w⟩
      refine ⟨(j,P.tag j x),fun y hy => ⟨hj y hy,fun e => ?_⟩⟩
      have k : x = y := Classical.byContradiction fun ne => dup ⟨y,hy,e.symm,ne⟩
      exact congrArg (P.tag j) k.symm
    exact ⟨(j,P.default),fun v hv => ⟨hj v hv,fun e => (z ⟨v,hv,e⟩).elim⟩⟩
  exact ⟨fun b => Classical.choose (ex b),fun v hv b => Classical.choose_spec (ex b) v hv⟩

theorem unique (h : face P S) (t : passes P S) : single P S := by
  intro x y a b e
  apply Classical.byContradiction
  intro n
  obtain ⟨j,_,w⟩ := h x y a b e n
  obtain ⟨v,hv,k⟩ := t j
  exact (w v hv).1 k

theorem spans (h : passes P S) (b : B) : ∃ v, S v ∧ P.block v = b := by
  obtain ⟨j,w⟩ := P.cover b
  obtain ⟨v,hv,z⟩ := h j
  exact ⟨v,hv,(w v).mp z⟩

theorem full (h : solution P S) : maximal (face P) S := by
  refine ⟨fun x y a b e n => (n (h.1 x y a b e)).elim,?_⟩
  intro T t s v hv
  have q : passes P T := by
    intro j
    obtain ⟨x,a,b⟩ := h.2 j
    exact ⟨x,s x a,b⟩
  obtain ⟨x,a,b⟩ := spans h.2 (P.block v)
  exact (unique t q x v (s x a) hv b) ▸ a

theorem ceiling (m : maximal (face P) S) (n : ¬solution P S) : ∃ a, S = box P a := by
  obtain ⟨a,u⟩ := recover m.1 (fun t => n ⟨unique m.1 t,t⟩)
  exact ⟨a,antisym u (m.2 _ (boxes _ a) u)⟩

theorem separates [Nonempty B] (h : passes P S) (a : Code B J Q) : ¬sub S (box P a) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨v,hv,k⟩ := h (a b).1
  exact fun g => (g v hv b).1 k

theorem hitsIff : SelectorPadding.hits (dual P) S ↔ ∀ a, ¬sub S (box P a) := by
  constructor
  · intro h a s
    obtain ⟨v,hv,g⟩ := h _ ⟨a,rfl⟩
    exact g (s v hv)
  rintro h _ ⟨a,rfl⟩
  exact Classical.byContradiction fun n => h a
    (fun v hv => Classical.byContradiction fun g => n ⟨v,hv,g⟩)

theorem minimal [Nonempty B] (h : solution P S) : SelectorPadding.minimal (dual P) S := by
  refine ⟨hitsIff.mpr (separates h.2),?_⟩
  intro T s t v hv
  have g : passes P T := by
    apply Classical.byContradiction
    intro n
    obtain ⟨a,u⟩ := recover (downward P T S s (full h).1) n
    exact hitsIff.mp t a u
  obtain ⟨x,a,b⟩ := spans g (P.block v)
  exact (h.1 x v (s _ a) hv b) ▸ a

theorem large (c : collisions P d) (m : SelectorPadding.minimal (dual P) S)
    (wide : ∀ L : List V, L.length ≤ d+2 → ¬sub S (pts L)) : solution P S := by
  have f : face P S := by
    apply Classical.byContradiction
    intro n
    obtain ⟨L,l,s,t⟩ := obstruction c S n
    have u : SelectorPadding.hits (dual P) (pts L) :=
      hitsIff.mpr fun a b => t (downward P _ _ b (boxes P a))
    exact wide L l (m.2 _ s u)
  have p : passes P S := by
    apply Classical.byContradiction
    intro n
    obtain ⟨a,u⟩ := recover f n
    exact hitsIff.mp m.1 a u
  exact ⟨unique f p,p⟩
end FiberRank
