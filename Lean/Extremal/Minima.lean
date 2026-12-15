import Flat
open Layers Flat
open scoped Classical
namespace Minima
variable {V : Type} {G H : Rel V} {L : List V} {x y : V} {k : Nat}

def DegreeFloor (L : List V) (G : Rel V) (k : Nat) := ∀ x, k ≤ L.countP (G x)
def SupportFloor (L : List V) (G : Rel V) (k : Nat) :=
  ∀ x y, G x y = true → k ≤ L.countP (U G x y)

theorem coreFloor (L : List V) (G : Rel V) (k : Nat) :
    DegreeFloor L G k ↔ ∀ x, Member L G k x := by
  constructor
  · intro h x
    refine ⟨fun _ => true,rfl,fun y _ => ?_⟩
    simpa [core] using h y
  · intro h x
    obtain ⟨X,a,p⟩ := h x
    exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (p _ a)).2)
      (countMono L (fun z b => (Bool.and_eq_true_iff.mp b).1))

theorem trussFloor (s : Sym G) (L : List V) (k : Nat) :
    SupportFloor L G k ↔ ∀ x y, G x y = true → InUnd L k G x y := by
  constructor
  · intro h i j e
    exact ⟨G,s,fun _ _ q => q,fun x y r =>
      Bool.and_eq_true_iff.mpr ⟨r,decide_eq_true (h x y r)⟩,e⟩
  · intro h x y e
    obtain ⟨D,_,sub,ok,a⟩ := h x y e
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono L k D G sub x y (ok x y a))).2

theorem floors (s : Sym G) (t : Sym H) (sub : Sub G H)
    (c : ∀ k x, Member L G k x ↔ Member L H k x)
    (r : ∀ k x y, G x y = true → (InUnd L k G x y ↔ InUnd L k H x y)) :
    (∀ k, DegreeFloor L G k ↔ DegreeFloor L H k) ∧
    (∀ k, SupportFloor L H k → SupportFloor L G k) := by
  constructor
  · intro k
    simp only [coreFloor,c]
  · intro k u
    exact (trussFloor s L k).mpr fun x y e =>
      (r k x y e).mpr ((trussFloor t L k).mp u x y (sub x y e))

theorem fixed (all : ∀ x, x ∈ L) (sub : Sub G H)
    (eq : L.countP (G x) = L.countP (H x)) : G x = H x := by
  funext y
  have le : (L.erase y).countP (G x) ≤ (L.erase y).countP (H x) :=
    countMono _ (sub x)
  rw [(List.perm_cons_erase (all y)).countP_eq,
      (List.perm_cons_erase (all y)).countP_eq,List.countP_cons,List.countP_cons] at eq
  have u := sub x y
  cases a : G x y <;> cases b : H x y <;> simp [a,b] at u eq ⊢ <;> omega

theorem anchor (all : ∀ x, x ∈ L) (sub : Sub G H) (fl : DegreeFloor L G k)
    (hit : ¬DegreeFloor L H (k+1)) :
    ∃ x, L.countP (H x) = k ∧ G x = H x := by
  apply Classical.byContradiction
  intro no
  apply hit
  intro x
  have a := fl x
  have p := countMono L (sub x)
  by_cases e : L.countP (H x) = k
  · exact (no ⟨x,e,fixed all sub (by omega)⟩).elim
  omega

theorem twoAnchors (all : ∀ x, x ∈ L) (sub : Sub G H)
    (fl : DegreeFloor L G (L.length-4)) (n : 8 ≤ L.length)
    (hit : ¬SupportFloor L H (L.length-8+1)) :
    ∃ x y, H x y = true ∧ G x = H x ∧ G y = H y ∧
      L.countP (H x) = L.length-4 ∧ L.countP (H y) = L.length-4 ∧
      ∀ z, H x z = true ∨ H y z = true := by
  apply Classical.byContradiction
  intro no
  apply hit
  intro x y e
  have i := inter (H x) (H y) L
  have a := fl x
  have b := fl y
  have p := countMono L (sub x)
  have q := countMono L (sub y)
  unfold U
  apply Classical.byContradiction
  intro low
  refine no ⟨x,y,e,fixed all sub (by omega),fixed all sub (by omega),by omega,by omega,?_⟩
  intro z
  have w := inter (H x) (H y) (L.erase z)
  have l := List.length_erase_of_mem (all z)
  rw [(List.perm_cons_erase (all z)).countP_eq,
      (List.perm_cons_erase (all z)).countP_eq,List.countP_cons,List.countP_cons] at i
  by_cases u : H x z = true
  · exact .inl u
  right
  apply Classical.byContradiction; intro v
  rw [(List.perm_cons_erase (all z)).countP_eq,List.countP_cons] at low
  have px := Nat.le_trans a p
  have py := Nat.le_trans b q
  rw [(List.perm_cons_erase (all z)).countP_eq,List.countP_cons] at px py
  simp only [if_neg u,if_neg v] at i px py
  simp [u,v] at low
  omega
#print axioms floors
#print axioms anchor
#print axioms twoAnchors
end Minima
