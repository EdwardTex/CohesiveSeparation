import BlendFlow

namespace BlendFeedback
open BlendFlow
variable {X W : Type} (g : Net X W) (root : X)

-- Gates other than the control have at least one non-free port.
-- Every enabled choice there points down, or to the control.
def descends (rank : X → Nat) :=
  ∀ x, x ≠ root → ∃ s, ¬g.free x s ∧
    ∀ w, g.src w = x → g.side w = s → g.enabled w →
      g.dst w = root ∨ rank (g.dst w) < rank x

theorem feedback {rank : X → Nat} (order : descends g root rank)
    {l : X → Prop} (v : valid g l) :
    ∀ x, l x → l root := by
  have aux : ∀ n, ∀ x, rank x < n → l x → l root := by
    intro n
    induction n with
    | zero => intro x h; omega
    | succ n ih =>
      intro x h a
      by_cases eq : x = root
      · exact eq ▸ a
      obtain ⟨s,f,next⟩ := order x eq
      obtain ⟨w,b,c,d,e⟩ := (v x a s).resolve_left f
      rcases next w b c d with m|m
      · exact m ▸ e
      · exact ih _ (by omega) e
  exact fun x h => aux (rank x + 1) x (by omega) h

theorem global {rank : X → Nat} (order : descends g root rank) :
    (∃ l r, boxes g l r ∧ ((∃ x, l x) ∨ (∃ w, r w))) ↔
    ∃ l, valid g l ∧ l root := by
  constructor
  · rintro ⟨l,r,h,k⟩
    have v := project g h
    refine ⟨l,v,?_⟩
    rcases k with ⟨x,hx⟩|⟨w,hw⟩
    · exact feedback g root order v x hx
    · exact feedback g root order v _ (endpoints g h w hw).2.1
  · rintro ⟨l,v,h⟩
    exact ⟨l,both g l,extend g v,.inl ⟨root,h⟩⟩

end BlendFeedback
