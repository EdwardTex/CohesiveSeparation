import WingHistory

namespace TwinThreshold
open TwinWing ButterflyBlock BiLoss Cone BlockTools
variable {R C : Type} {G : Mat R C} {x : R} {y b z : C} {k : Nat}

def tracks (G : Mat R C) (y b : C) :=
  ∃ a, G a y ∧ G a b ∧ ∀ j, G a j → j=y ∨ j=b

theorem saturated (n : ¬G x y) (t : twins (add G x y) x k)
    (w : ∃ c, G x c ∧ c ≠ b) (u : G x b) (h : tracks G y b) :
    Many (k+1) (fun a => G a y ∧ G a b) := by
  obtain ⟨a,p,q,r⟩ := h
  obtain ⟨c,v,d⟩ := w
  have notFull : ¬TwinWingRaw.full G x y a := by
    intro f
    have g : G a c := by rw [f.2]; exact .inl v
    exact n ((r _ g).resolve_right d ▸ v)
  refine mono ?_ (addOne a (TwinWingRaw.supply t) notFull)
  rintro i (rfl|e)
  · exact ⟨p,q⟩
  rw [e.2]
  exact ⟨.inr ⟨rfl,rfl⟩,.inl u⟩

theorem existed (t : twins (add G x y) x (k+1)) (u : G x b)
    (only : ∀ c, G x c → c=b) : tracks G y b := by
  obtain ⟨f,p,_⟩ := TwinWingRaw.supply t
  refine ⟨f 0,?_,?_,?_⟩ <;> rw [(p 0).2]
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl u
  exact fun _ h => h.elim (fun g => .inr (only _ g)) (fun g => .inl g.2)

theorem unique (d : z ≠ y)
    (e : ∀ a, add G x y a y ↔ G a z) (h : tracks G y b) : z=b := by
  obtain ⟨a,p,_,s⟩ := h
  exact (s _ ((e _).mp (.inl p))).resolve_left d

theorem firstPair (e : ∀ a, add G x y a y ↔ G a z)
    (only : ∀ c, G x c → c=b) :
    z=b ∧ ∀ a, (add G x y a y ∧ add G x y a b) ↔ add G x y a y := by
  have eq := only z ((e x).mp (.inr ⟨rfl,rfl⟩))
  subst b
  exact ⟨rfl,fun a => ⟨And.left,fun p => ⟨p,.inl ((e a).mp p)⟩⟩⟩

end TwinThreshold
