import EventStar

namespace CoverStar
open EventStar (Tri Star)

-- E contains exactly the present pairs. R ranges over common minimal
-- clauses. M and N are the sets of types before and after the edit.
variable {E A C : Type} {T : E → E → E → Prop} {M N : E → A → Prop}
  {R : C → A → A → Prop} {X Y : E → Prop} {e : E}

def Enough (T : E → E → E → Prop) (R : C → A → A → Prop)
    (M : E → A → Prop) (X : E → Prop) (a : E) :=
  ∀ i, ∃ b c p q, T a b c ∧ X b ∧ X c ∧ M b p ∧ M c q ∧ R i p q

def Valid (T : E → E → E → Prop) (R : C → A → A → Prop)
    (M : E → A → Prop) (X : E → Prop) := ∀ a, X a → Enough T R M X a

structure Greatest (T : E → E → E → Prop) (R : C → A → A → Prop)
    (M : E → A → Prop) (X : E → Prop) : Prop where
  ok : Valid T R M X
  top : ∀ Z, Valid T R M Z → ∀ a, Z a → X a

structure Edit (T : E → E → E → Prop) (M N : E → A → Prop) (e : E)
    : Prop extends Tri T where
  fixed : ∀ a, a ≠ e → ∀ p, N a p ↔ M a p
  present : ∀ a, ∃ p, N a p

theorem undo (h : Edit T M N e) (x : Greatest T R M X) (y : Greatest T R N Y)
    (safe : ∀ a, Y a → Star T e a → X a) : ∀ a, Y a → X a := by
  have ok : Valid T R M (fun a => X a ∨ Y a) := by
    intro a ha i
    by_cases t : X a
    · obtain ⟨b,c,p,q,w,l,r,v,u,s⟩ := x.ok a t i
      exact ⟨b,c,p,q,w,.inl l,.inl r,v,u,s⟩
    have ya := ha.resolve_left t
    obtain ⟨b,c,p,q,w,l,r,v,u,s⟩ := y.ok a ya i
    have bn : b ≠ e := by
      rintro rfl
      exact t (safe a ya (.inr ⟨c,h.swap (h.rotate w)⟩))
    have cn : c ≠ e := by
      rintro rfl
      exact t (safe a ya (.inr ⟨b,h.rotate (h.rotate w)⟩))
    exact ⟨b,c,p,q,w,.inr l,.inr r,(h.fixed _ bn _).mp v,(h.fixed _ cn _).mp u,s⟩
  exact fun a z => x.top _ ok a (.inr z)

theorem rise (h : Edit T M N e) (x : Greatest T R M X) (y : Greatest T R N Y)
    (cover : ∀ i p, ∃ q, N e q ∧ R i p q) :
    (∃ a, Y a ∧ ¬X a) ↔
    Enough T R M (fun _ => True) e ∧ ∃ a, Star T e a ∧ ¬X a := by
  constructor
  · rintro ⟨a,s,n⟩
    have live : Y e := by
      apply Classical.byContradiction
      intro miss
      have old : Valid T R M Y := by
        intro v u i
        obtain ⟨b,c,p,q,t,l,r,w,z,k⟩ := y.ok v u i
        exact ⟨b,c,p,q,t,l,r,(h.fixed b (fun eq => miss (eq ▸ l)) _).mp w,
          (h.fixed c (fun eq => miss (eq ▸ r)) _).mp z,k⟩
      exact n (x.top _ old a s)
    constructor
    · intro i
      obtain ⟨b,c,p,q,t,_,_,l,r,w⟩ := y.ok e live i
      exact ⟨b,c,p,q,t,trivial,trivial,(h.fixed _ (h.diff t).symm _).mp l,
        (h.fixed _ (h.diff (h.swap t)).symm _).mp r,w⟩
    exact Classical.byContradiction fun none =>
      n (undo h x y (fun b _ t => Classical.byContradiction fun no => none ⟨b,t,no⟩) a s)
  · rintro ⟨u,a,t,n⟩
    have ok : Valid T R N (Star T e) := by
      rintro v (rfl|⟨b,s⟩) i
      · obtain ⟨b,c,p,q,d,_,_,l,r,w⟩ := u i
        exact ⟨b,c,p,q,d,.inr ⟨c,d⟩,.inr ⟨b,h.swap d⟩,
          (h.fixed _ (h.diff d).symm _).mpr l,(h.fixed _ (h.diff (h.swap d)).symm _).mpr r,w⟩
      obtain ⟨p,l⟩ := h.present b
      obtain ⟨q,r,g⟩ := cover i p
      exact ⟨b,e,p,q,h.rotate s,.inr ⟨v,h.swap s⟩,.inl rfl,l,r,g⟩
    exact ⟨a,y.top _ ok a t,n⟩

-- When the rows coincide, every new use has an old substitute.
theorem unchanged (x : Greatest T R M X) (y : Greatest T R N Y)
    (sub : ∀ a p, N a p → ∃ q, M a q ∧ ∀ i b, R i p b ↔ R i q b)
    (sym : ∀ i a b, R i a b → R i b a) :
    ∀ a, Y a → X a := by
  apply x.top Y
  intro a l i
  obtain ⟨b,c,p,q,t,u,v,m,n,d⟩ := y.ok a l i
  obtain ⟨p',z,f⟩ := sub b p m
  obtain ⟨q',w,g⟩ := sub c q n
  exact ⟨b,c,p',q',t,u,v,z,w,sym _ _ _ ((g _ _).mp (sym _ _ _ ((f _ _).mp d)))⟩

end CoverStar
