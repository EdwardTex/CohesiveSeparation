import Maximal
namespace Layers
open Cohesive
open scoped Classical
variable {V : Type}
def UChange (L : List V) (G H : Rel V) (x y : V) : Prop :=
  ¬ ∀ t, InUnd L t G x y ↔ InUnd L t H x y
def DChange (L : List V) (G H : Rel V) (x y : V) : Prop :=
  ¬ ∀ c f, InSome (dir L c f) G x y ↔ InSome (dir L c f) H x y

theorem invert (t : Nat) : need (2*t) (3*t) = t := by unfold need; omega

theorem change {G H : Rel V} (g : Sym G) (h : Sym H) (L : List V) (x y : V)
    {i j : C} (a : arc i j = true) :
    DChange (copies L) (lift G) (lift H) (x,i) (y,j) ↔ UChange L G H x y := by
  apply not_congr
  constructor
  · intro same t
    have eq := same (2*t) (3*t)
    rwa [maximal g L x y a,maximal h L x y a,invert] at eq
  · intro same c f
    rw [maximal g L x y a,maximal h L x y a]
    exact same _

theorem flipU (L : List V) (G : Rel V) (x y : V) (t : Nat) :
    InUnd L t G x y → InUnd L t G y x := by
  rintro ⟨X,s,b,p,e⟩
  exact ⟨X,s,b,p,(s y x).trans e⟩

def colorPairs : List (C × C) :=
  (colors.flatMap (fun i => colors.map (fun j => (i,j)))).filter (fun p => arc p.1 p.2)
def fiber (x y : V) : List ((V × C) × (V × C)) :=
  colorPairs.map (fun p => ((x,p.1),(y,p.2))) ++
  colorPairs.map (fun p => ((y,p.1),(x,p.2)))

theorem fiberSize (x y : V) : (fiber x y).length = 42 := by
  have n : colorPairs.length = 21 := by decide
  simp [fiber,n]

theorem fiberChange {G H : Rel V} (g : Sym G) (h : Sym H) (L : List V)
    (x y : V) (p : (V × C) × (V × C)) (m : p ∈ fiber x y) :
    DChange (copies L) (lift G) (lift H) p.1 p.2 ↔ UChange L G H x y := by
  simp only [fiber,List.mem_append,List.mem_map] at m
  rcases m with ⟨q,u,rfl⟩|⟨q,u,rfl⟩
  · exact change g h L x y (List.mem_filter.mp u).2
  · rw [change g h L y x (List.mem_filter.mp u).2]
    apply not_congr
    constructor <;> intro eq t
    · exact ⟨fun a => flipU _ _ _ _ _ ((eq t).mp (flipU _ _ _ _ _ a)),
             fun a => flipU _ _ _ _ _ ((eq t).mpr (flipU _ _ _ _ _ a))⟩
    · exact ⟨fun a => flipU _ _ _ _ _ ((eq t).mp (flipU _ _ _ _ _ a)),
             fun a => flipU _ _ _ _ _ ((eq t).mpr (flipU _ _ _ _ _ a))⟩

-- Take E to enumerate each undirected pair in the union of the snapshots once.
theorem countChanges {G H : Rel V} (g : Sym G) (h : Sym H) (L : List V)
    (E : List (V × V)) :
    (E.flatMap (fun e => fiber e.1 e.2)).countP
      (fun p => decide (DChange (copies L) (lift G) (lift H) p.1 p.2)) =
    42 * E.countP (fun e => decide (UChange L G H e.1 e.2)) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.flatMap_cons,List.countP_append,ih,List.countP_cons,Nat.mul_add]
    by_cases u : UChange L G H e.1 e.2
    · have eq : (fiber e.1 e.2).countP
          (fun p => decide (DChange (copies L) (lift G) (lift H) p.1 p.2)) = 42 := by
        rw [← fiberSize e.1 e.2]
        apply List.countP_eq_length.mpr
        exact fun p hp => decide_eq_true ((fiberChange g h L _ _ p hp).mpr u)
      simp [eq,u,Nat.add_comm]
    · have eq : (fiber e.1 e.2).countP
          (fun p => decide (DChange (copies L) (lift G) (lift H) p.1 p.2)) = 0 := by
        apply List.countP_eq_zero.mpr
        exact fun p hp w => u ((fiberChange g h L _ _ p hp).mp (of_decide_eq_true w))
      simp [eq,u]

#print axioms countChanges
end Layers
