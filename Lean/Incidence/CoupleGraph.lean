import ForkCover
import SparseMask

namespace CoupleGraph
open DeltaFamily ForkCover

variable {V : Type} {req base cur : Family V} {E F : SetOf V}

-- Vertex eligibility and prior activation are checked separately.
def edge (req base : Family V) (E F : SetOf V) :=
  E ≠ F ∧ ∀ G, req G → sub G (union E F) → G ≠ E → G ≠ F → base G

def past (req base cur : Family V) (E F : SetOf V) :=
  req F ∧ cur F ∧ ¬base F ∧ F ≠ E

def mask (req base cur : Family V) (E F : SetOf V) :=
  past req base cur E F ∧ active req cur (union E F)

theorem symm (h : edge req base E F) : edge req base F E :=
  ⟨Ne.symm h.1,fun G a b u v => h.2 G a (fun x m => (b x m).symm) v u⟩

theorem hit (le : ∀ G, base G → cur G) (a : cur E)
    (b : past req base cur E F) (h : edge req base E F) : mask req base cur E F := by
  refine ⟨b,?_⟩
  intro G r s
  by_cases x : G = E
  · exact x.symm ▸ a
  by_cases y : G = F
  · exact y.symm ▸ b.2.1
  exact le _ (h.2 G r s x y)

-- Every actual partner not joined by a static edge supplies a third
-- insertion, itself a partner of the new vertex.
theorem third (a : mask req base cur E F) (n : ¬edge req base E F) :
    ∃ G, mask req base cur E G ∧ G ≠ F ∧ sub G (union E F) := by
  apply Classical.byContradiction
  intro no
  refine n ⟨Ne.symm a.1.2.2.2,?_⟩
  intro G r s x y
  apply Classical.byContradiction
  intro z
  exact no ⟨G,⟨⟨r,a.2 G r s,z,x⟩,fun J m k =>
    a.2 J m (fun v t => (k v t).elim Or.inl (s v))⟩,y,s⟩

theorem exactEdge (le : ∀ G, base G → cur G) (a : cur E)
    (b : past req base cur E F)
    (free : ∀ G, past req base cur E G → G ≠ F → ¬sub G (union E F)) :
    mask req base cur E F ↔ edge req base E F := by
  refine ⟨fun h => ?_,hit le a b⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨G,t,q,r⟩ := third h n
  exact free G t.1 q r

-- A disjoint union of at most two singleton traces cannot cover a triple.
theorem linearThree (A B C : SetOf V)
    (u : ∀ x y, A x → A y → C x → C y → x = y)
    (v : ∀ x y, B x → B y → C x → C y → x = y)
    {x y z : V} (a : C x) (b : C y) (c : C z)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) : ¬sub C (union A B) := by
  intro s
  rcases s x a with g|g <;> rcases s y b with h|h
  · exact d (u x y g h a b)
  · exact (s z c).elim (fun k => e (u x z g k a c)) (fun k => f (v y z h k b c))
  · exact (s z c).elim (fun k => f (u y z h k b c)) (fun k => e (v x z g k a c))
  exact d (v x y g h a b)

end CoupleGraph
