import MoonBound
namespace Locked
open Pivot FivePoint MoonBound
open scoped Classical
variable {V : Type} {A B : Graph V} {U S : V → Prop} {x y : V}
def Fixed (A B : Graph V) (x : V) := ∀ z, A x z ↔ B x z
def skipVertex (U : V → Prop) (x z : V) := U z ∧ z ≠ x

theorem avoid (hx : U x) (s : ¬ S x) (fixed : Fixed A B x)
    (d : Changed A B U S) : Changed A B (skipVertex U x) S := by
  have down {G : Graph V} (m : MIS G U S) : MIS G (skipVertex U x) S :=
    ⟨fun z sz => ⟨m.1 _ sz,fun e => s (e ▸ sz)⟩,m.2.1,fun z h => m.2.2 _ h.1⟩
  have up {G H : Graph V} (f : Fixed G H x) (m : MIS G U S)
      (k : MIS H (skipVertex U x) S) : MIS H U S := by
    refine ⟨m.1,k.2.1,?_⟩
    intro z u
    by_cases e : z=x
    · subst z
      obtain ⟨w,a,b⟩ := (m.2.2 x hx).resolve_left s
      exact .inr ⟨w,a,(f w).mp b⟩
    exact k.2.2 _ ⟨u,e⟩
  intro eq
  exact d ⟨fun m => up fixed m (eq.mp (down m)),
    fun m => up (fun z => (fixed z).symm) m (eq.mpr (down m))⟩

theorem select (a : Simple A) (b : Simple B) (hx : U x) (s : S x)
    (fixed : Fixed A B x) (d : Changed A B U S) :
    Changed A B (Away A U x) (drop x S) := by
  have eq : Away A U x = Away B U x := by
    funext z; simp only [Away,fixed z]
  intro h
  apply d
  constructor
  · intro m
    have w := h.mp (remove a s m)
    rw [eq] at w; exact restore b hx s w
  · intro m
    have w := remove b s m
    rw [← eq] at w; exact restore a hx s (h.mpr w)

-- All bounds scaled by 18. No assumptions about a subproblem being frozen.
def Limit (A B : Graph V) (U : V → Prop) (k : Nat) :=
  ∀ L : Family V, L.Nodup → (∀ S ∈ L, Changed A B U S) → 18*L.length ≤ k

theorem branch (a : Simple A) (b : Simple B) (hx : U x) (fixed : Fixed A B x)
    {i j : Nat} (lo : Limit A B (skipVertex U x) i) (hi : Limit A B (Away A U x) j) :
    Limit A B U (i+j) := by
  intro L nd ok
  let p := fun S : V → Prop => decide (S x)
  let pos := L.filter p
  let neg := L.filter fun S => !(p S)
  have s (S) (m : S ∈ pos) : S x := of_decide_eq_true (List.mem_filter.mp m).2
  have n : (pos.map (drop x)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {S T} u v ne e =>
      ne (Pivot.injective (s S u) (s T v) e)) (nd.sublist List.filter_sublist)
  have h := hi _ n (by
    intro T t
    obtain ⟨S,m,rfl⟩ := List.mem_map.mp t
    exact select a b hx (s S m) fixed (ok _ (List.mem_filter.mp m).1))
  have l := lo neg (nd.sublist List.filter_sublist) (by
    intro S m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    exact avoid hx (by simpa [p] using v) fixed (ok _ u))
  rw [List.length_map] at h
  rw [partition L p]
  change 18*(pos.length+neg.length) ≤ _
  omega

def cap18 (n : Nat) : Nat :=
  (if n%3=0 then 32 else if n%3=1 then 36 else 33) * g n

theorem step (n : Nat) (h : 2 ≤ n) : cap18 (n+3) = 3 * cap18 n := by
  unfold cap18
  rw [plus n h,show (n+3)%3=n%3 by omega,Nat.mul_left_comm]

theorem arithmetic (n : Nat) (h : 9 ≤ n) :
    cap18 (n-1)+36*g (n-5) ≤ 30*g n ∧
    cap18 (n-2)+2*cap18 (n-5)+cap18 (n-8) ≤ 30*g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    match m with
    | 0 | 1 | 2 | 3 => decide
    | k+4 =>
      have w := ih (9+(k+1)) (by omega) (by omega)
      rw [show 9+(k+4)-1=9+(k+1)-1+3 by omega,
          show 9+(k+4)-2=9+(k+1)-2+3 by omega,
          show 9+(k+4)-5=9+(k+1)-5+3 by omega,
          show 9+(k+4)-8=9+(k+1)-8+3 by omega,
          show 9+(k+4)=9+(k+1)+3 by omega,
          step _ (by omega),step _ (by omega),step _ (by omega),step _ (by omega),
          plus _ (by omega),plus _ (by omega)]
      omega

theorem high (a : Simple A) (b : Simple B) (hx : U x) (fixed : Fixed A B x)
    {n : Nat} (m : 9 ≤ n) (lo : Limit A B (skipVertex U x) (cap18 (n-1)))
    (hi : Limit A B (Away A U x) (36*g (n-5))) (L : Family V)
    (nd : L.Nodup) (ok : ∀ S ∈ L, Changed A B U S) : 3*L.length ≤ 5*g n := by
  have := branch a b hx fixed lo hi L nd ok
  have := (arithmetic n m).1; omega

theorem far (a : Simple A) (b : Simple B) (hx : U x) (hy : U y)
    (ne : y ≠ x) (sep : ¬A x y) (fx : Fixed A B x) (fy : Fixed A B y)
    {n : Nat} (m : 9 ≤ n)
    (oo : Limit A B (skipVertex (skipVertex U x) y) (cap18 (n-2)))
    (oi : Limit A B (Away A (skipVertex U x) y) (cap18 (n-5)))
    (io : Limit A B (skipVertex (Away A U x) y) (cap18 (n-5)))
    (ii : Limit A B (Away A (Away A U x) y) (cap18 (n-8)))
    (L : Family V) (nd : L.Nodup) (ok : ∀ S ∈ L, Changed A B U S) :
    3*L.length ≤ 5*g n := by
  have l := branch a b (show skipVertex U x y from ⟨hy,ne⟩) fy oo oi
  have r := branch a b (show Away A U x y from ⟨hy,ne,sep⟩) fy io ii
  have := branch a b hx fx l r L nd ok
  have := (arithmetic n m).2; omega

#print axioms branch
#print axioms high
#print axioms far
end Locked
