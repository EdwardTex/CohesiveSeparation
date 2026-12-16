import FanStrip

namespace FanLoss
open BlendUnit RelayJoin FiveRead
variable {V : Type} {A : SetE V} {E X : Edge V} {w : V}

def sub (D F : Edge V) := ∀ v, D v → F v
def larger (D F : Edge V) := sub D F ∧ ∃ v, F v ∧ ¬D v
def add (D : Edge V) (x : V) : Edge V := fun y => D y ∨ y = x
def maximal (K : SetE V) (D : Edge V) :=
  K D ∧ ∀ F, K F → ¬larger D F

-- E is the inserted record, B = X - w. Its old facets B - i
-- have just one old completion each, with the same extra point w.
structure Locked (A : SetE V) (E X : Edge V) (w : V) : Prop where
  inside : sub E (drop X w)
  pivot : X w
  old : ∀ i, E i → full A (drop X i)
  only : ∀ i, E i → ∀ v, ¬drop (drop X w) i v →
    full A (add (drop (drop X w) i) v) → v = w

structure Complex (A : SetE V) (K : SetE V) : Prop where
  simplex : ∀ D, full A D → K D
  restrict : ∀ F D v, K F → sub D F → F v → ¬D v → A D →
    full A (add D v)

theorem swap (F : Edge V) (i j : V) : drop (drop F i) j = drop (drop F j) i := by
  funext x
  exact propext ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩

theorem loss {K L : SetE V} (g : Complex A K) (newTop : L X)
    (h : Locked A E X w) (i : V) (m : E i) :
    maximal K (drop X i) ∧ ¬maximal L (drop X i) := by
  have a := h.inside i m
  refine ⟨⟨g.simplex _ (h.old i m),?_⟩,fun live =>
    live.2 _ newTop ⟨fun _ k => k.1,i,a.1,fun k => k.2 rfl⟩⟩
  rintro F k ⟨u,v,b,c⟩
  have inc : sub (drop (drop X w) i) (drop X i) := fun _ r => ⟨r.1.1,r.2⟩
  have old : A (drop (drop X w) i) := by
    rw [swap]
    exact h.old i m w ⟨h.pivot,a.2.symm⟩
  have n : ¬drop (drop X w) i v := fun r => c (inc v r)
  have eq := h.only i m v n (g.restrict F _ v k (fun x t => u x (inc x t)) b n old)
  subst v
  exact c ⟨h.pivot,a.2.symm⟩

theorem distinct (h : Locked A E X w) (i j : V) (a : E i) (_b : E j)
    (eq : drop X i = drop X j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have t : drop X j i := ⟨(h.inside _ a).1,ne⟩
  rw [← eq] at t
  exact t.2 rfl

-- The full boundary of X gives a feasible support-two family.
def twice (R : SetE V) (D : Edge V) :=
  ∃ i j, i ≠ j ∧ ¬D i ∧ ¬D j ∧ full R (add D i) ∧ full R (add D j)

theorem blocked (h : Locked A E X w) (i : V) (a : E i) :
    ¬twice A (drop (drop X w) i) := by
  rintro ⟨x,y,n,u,v,p,q⟩
  exact n ((h.only i a x u p).trans (h.only i a y v q).symm)

def boundary (X : Edge V) : SetE V :=
  fun D => ∃ i j, X i ∧ X j ∧ i ≠ j ∧ D = drop (drop X i) j

theorem restore {D : Edge V} {i : V} (h : D i) : add (drop D i) i = D := by
  funext v
  apply propext
  constructor
  · rintro (m|rfl)
    · exact m.1
    · exact h
  · intro a
    by_cases eq : v = i
    · exact .inr eq
    · exact .inl ⟨a,eq⟩

theorem support (X : Edge V) (D : Edge V) (m : boundary X D) :
    twice (boundary X) D := by
  obtain ⟨i,j,a,b,n,rfl⟩ := m
  have all (x) (t : X x) : full (boundary X) (drop X x) :=
    fun y u => ⟨x,y,t,u.1,u.2.symm,rfl⟩
  refine ⟨i,j,n,fun r => r.1.2 rfl,fun r => r.2 rfl,?_,?_⟩
  · rw [swap,restore (show drop X j i from ⟨a,n⟩)]
    exact all j b
  · rw [restore (show drop X i j from ⟨b,n.symm⟩)]
    exact all i a

end FanLoss
