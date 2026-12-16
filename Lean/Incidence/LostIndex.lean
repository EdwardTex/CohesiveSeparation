import CloneCone
import TwinWingRaw

/- Hyperedge roles A_i, D_j, E_j. A switch witness uses i ≠ j.
   D alone may receive extra witnesses, fewer than the threshold. -/
namespace LostIndex
open Cone BlockTools
variable {k : Nat} {A D E J : Fin (k+1) → Prop} {x : Fin (k+1)}

structure Gate (J A D E : Fin (k+1) → Prop) : Prop where
  first : ∀ i, A i → J i ∧ Many k (fun j => j ≠ i ∧ D j ∧ E j)
  last : ∀ j, E j → Many k (fun i => i ≠ j ∧ A i ∧ D j)
  port : ∀ j, D j → E j ∧ ∃ i, i ≠ j ∧ A i

theorem allOthers {F : Fin (k+1) → Prop} (p : Many k F)
    (n : ¬F x) {i : Fin (k+1)} (e : i ≠ x) : F i :=
  (CloneCone.allUsed (addOne x p n) i).resolve_left e

theorem distinct (p : 2 ≤ k) (i : Fin (k+1)) : Many k (fun j => j ≠ i) := by
  cases k with
  | zero => omega
  | succ n =>
    exact mono (fun _ q => q.1)
      (TwinWingRaw.others (P:=fun _ => True)
        (k:=n) ⟨id,fun _ => trivial,fun _ _ h => h⟩ i)

theorem off (p : 2 ≤ k) (h : Gate J A D E) (m : ¬J x) :
    (∀ i, ¬A i) ∧ (∀ j, ¬D j) ∧ (∀ j, ¬E j) := by
  have same : ∀ j, E j → j=x := by
    intro j b
    apply Classical.byContradiction
    intro n
    have u := allOthers (h.last j b) (x:=j) (fun r => r.1 rfl) (Ne.symm n)
    exact m (h.first _ u.2.1).1
  have first : ∀ i, ¬A i := by
    intro i a
    have t := single x (h.first _ a).2 (fun j b => same _ b.2.2)
    omega
  have port : ∀ j, ¬D j := by
    intro j d
    obtain ⟨_,i,_,a⟩ := h.port j d
    exact first _ a
  refine ⟨first,port,?_⟩
  intro j e
  have b := empty (h.last _ e) (fun _ q => first _ q.2.1)
  omega

theorem on (p : 2 ≤ k) (m : ∀ i, J i) :
    Gate J (fun _ => True) (fun _ => True) (fun _ => True) := by
  constructor
  · exact fun i _ => ⟨m i,mono (fun _ n => ⟨n,trivial,trivial⟩) (distinct p i)⟩
  · exact fun j _ => mono (fun _ n => ⟨n,trivial,trivial⟩) (distinct p j)
  intro j _
  obtain ⟨f,h,_⟩ := distinct p j
  exact ⟨trivial,f ⟨0,by omega⟩,h _,trivial⟩

theorem signal (p : 2 ≤ k) :
    (∃ A D E, Gate J A D E ∧ D x) ↔ ∀ i, J i := by
  refine ⟨?_,fun m => ⟨_,_,_,on p m,trivial⟩⟩
  rintro ⟨A,D,E,h,d⟩ i
  exact Classical.byContradiction fun n => (off p h n).2.1 x d

end LostIndex
