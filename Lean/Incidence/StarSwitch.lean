import CauseHub

namespace StarSwitch
open Cone
variable {V : Type} {G D : V → V → Prop} {a b x y z h u : V} {k : Nat}

def valid (G D : V → V → Prop) (k : Nat) :=
  (∀ v w, D v w → G v w) ∧ (∀ v w, D v w → D w v) ∧
  ∀ v w, D v w → Many k (fun t => D v t ∧ D w t)

theorem prune (v : valid G D k) (e : D a b) (L : List V)
    (cover : ∀ w, G a w → G b w → w ∈ L) : k ≤ L.length :=
  BlockTools.bound (v.2.2 _ _ e) fun w t => cover w (v.1 _ _ t.1) (v.1 _ _ t.2)

-- The new edges of a K4 attached along one pair have only two third vertices.
theorem thin (v : valid G D 3) {r s : V}
    (cover : ∀ w, G a w → G b w → w = r ∨ w = s) : ¬D a b := by
  intro e
  have t := prune v e [r,s] (by
    intro w i j
    simpa using cover w i j)
  simp at t

theorem force {P : V → Prop} (n : Many 3 P)
    (lim : ∀ w, P w → w = u ∨ w = y ∨ w = h) : P y ∧ P h := by
  constructor
  · apply Classical.byContradiction
    intro no
    have t := BlockTools.bound (xs:=[u,h]) n (by
      intro w l
      rcases lim w l with rfl|rfl|rfl
      · simp
      · exact (no l).elim
      · simp)
    simp at t
  · apply Classical.byContradiction
    intro no
    have t := BlockTools.bound (xs:=[u,y]) n (by
      intro w l
      rcases lim w l with rfl|rfl|rfl
      · simp
      · simp
      · exact (no l).elim)
    simp at t

-- All other common neighbors touch a private edge eliminated by 'thin'.
theorem requires (v : valid G D 3) (e : D x z)
    (lim : ∀ w, D x w → D z w → w = u ∨ w = y ∨ w = h) : G x y ∧ D h z := by
  obtain ⟨l,r⟩ := force (v.2.2 _ _ e) (fun w p => lim w p.1 p.2)
  exact ⟨v.1 _ _ l.1,v.2.1 _ _ r.2⟩

theorem supply (uy : u ≠ y) (uh : u ≠ h) (yh : y ≠ h)
    (path : D x u ∧ D z u) (on : D x y ∧ D z y) (hub : D x h ∧ D z h) :
    Many 3 (fun w => D x w ∧ D z w) :=
  (three _).mpr ⟨u,y,h,path,on,hub,uy,uh,yh⟩

-- At support four even a live path, switch and apex together do not suffice.
theorem ceiling (v : valid G D k) (e : D x z)
    (lim : ∀ w, D x w → D z w → w = u ∨ w = y ∨ w = h) : k ≤ 3 := by
  have t := BlockTools.bound (xs:=[u,y,h]) (v.2.2 _ _ e) (by
    intro w p
    simpa using lim w p.1 p.2)
  exact t

end StarSwitch
