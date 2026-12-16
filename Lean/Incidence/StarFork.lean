import StarSplice
import StarLevel

namespace StarFork
open StarSplice StarBarrier StarLevel
variable {V : Type} {B G H R W D : V → V → Prop} {S T U : V → Prop}
  {k : Nat} {x y z p : V}

theorem exclude (f : frozen B D) (r : raises B G k S) :
    ¬good D k (both S T) := by
  obtain ⟨_,q,l,n⟩ := r
  exact fun d => n ((f _ _).mp ⟨_,d,Or.inl l⟩)

-- In the graph for (I union K) minus i, the edge xz from K remains.
-- If I left z out, z restores both endpoints x and y of the lost edge.
theorem pull (r : raises B (add G x y) k S) (v : good (add H x y) k U)
    (g : sub G D) (h : sub H D) (f : frozen B D)
    (d : x ≠ y) (l : S x) (m : S y) (zU : U z) (a : D x z) (b : D y z) : S z :=
  forced r.1 v g h d l m zU a b (exclude f r)

-- Three positive snapshots. G and H omit the two singleton edges from
-- I and J respectively. R,W are the two corresponding omissions from K.
-- D is the union of I and J after removing both singleton switches.
theorem fork {D₁ D₂ : V → V → Prop}
    (i : raises B (add G x y) k S) (j : raises B (add H x z) k T)
    (li : frozen B G) (lj : frozen B H)
    (v : good (add R x y) k U) (w : good (add W x z) k U)
    (yU : U y) (zU : U z)
    (g₁ : sub G D₁) (r : sub R D₁) (h₂ : sub H D₂) (b : sub W D₂)
    (f₁ : frozen B D₁) (f₂ : frozen B D₂)
    (a₁ : D₁ x z) (a₂ : D₂ x y) (c₁ : D₁ y z) (c₂ : D₂ z y)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (g : sub G D) (h : sub H D)
    (u : S p) (e : D x p) (fresh : ¬add H x z x p) : ¬frozen B D := by
  obtain ⟨sx,sy⟩ := endpoints li i
  obtain ⟨tx,tz⟩ := endpoints lj j
  have sz := pull i v g₁ r f₁ xy sx sy zU a₁ c₁
  have ty := pull j w h₂ b f₂ xz tx tz yU a₂ c₂
  exact fun f => exclude f i (center i.1 j.1 g h xy xz yz sz ty tx u e fresh)

-- A second possibility in the unrestricted model is two disjoint
-- singleton edges. Both endpoints on each side can be pulled across.
theorem apart {a b c d : V} {D₁ D₂ : V → V → Prop}
    (i : raises B (add G a b) k S) (j : raises B (add H c d) k T)
    (li : frozen B G) (lj : frozen B H)
    (v : good (add R a b) k U) (w : good (add W c d) k U)
    (au : U a) (bu : U b) (cu : U c) (du : U d)
    (g₁ : sub G D₁) (r : sub R D₁) (h₂ : sub H D₂) (b' : sub W D₂)
    (f₁ : frozen B D₁) (f₂ : frozen B D₂)
    (ac : D₁ a c) (bc : D₁ b c) (ad : D₁ a d) (bd : D₁ b d)
    (ca : D₂ c a) (da : D₂ d a) (cb : D₂ c b) (db : D₂ d b)
    (ab : a ≠ b) (cd : c ≠ d)
    (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d)
    (g : sub G D) (h : sub H D) : ¬frozen B D := by
  obtain ⟨sa,sb⟩ := endpoints li i
  obtain ⟨tc,td⟩ := endpoints lj j
  have sc := pull i v g₁ r f₁ ab sa sb cu ac bc
  have sd := pull i v g₁ r f₁ ab sa sb du ad bd
  have ta := pull j w h₂ b' f₂ cd tc td au ca da
  have tb := pull j w h₂ b' f₂ cd tc td bu cb db
  exact fun f => exclude f i (disjoint i.1 j.1 g h nac nad nbc nbd ta tb sc sd)

end StarFork
