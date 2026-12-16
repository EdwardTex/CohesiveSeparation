import EventStar

namespace ParityStar
open EventStar (Tri Star)
variable {E : Type} {T : E → E → E → Prop} {M N : E → Bool → Prop}
  {X Y : E → Prop} {e : E}

def Enough (T : E → E → E → Prop) (M : E → Bool → Prop)
    (X : E → Prop) (a : E) :=
  ∀ i : Bool, ∃ b c p q, T a b c ∧ X b ∧ X c ∧ M b p ∧ M c q ∧ (p ^^ q) = i

def Valid (T : E → E → E → Prop) (M : E → Bool → Prop) (X : E → Prop) :=
  ∀ a, X a → Enough T M X a

structure Greatest (T : E → E → E → Prop) (M : E → Bool → Prop)
    (X : E → Prop) : Prop where
  ok : Valid T M X
  top : ∀ Z, Valid T M Z → ∀ a, Z a → X a

structure Edit (T : E → E → E → Prop) (M N : E → Bool → Prop) (e : E)
    : Prop extends Tri T where
  fixed : ∀ a, a ≠ e → ∀ p, N a p ↔ M a p
  both : ∀ p, N e p
  present : ∀ a, ∃ p, N a p

theorem raw (h : Edit T M N e) (v : Valid T N Y) (u : Y e) :
    Enough T M (fun _ => True) e := by
  intro i
  obtain ⟨b,c,p,q,t,_,_,l,r,w⟩ := v e u i
  exact ⟨b,c,p,q,t,trivial,trivial,(h.fixed _ (h.diff t).symm _).mp l,
    (h.fixed _ (h.diff (h.swap t)).symm _).mp r,w⟩

theorem fill (h : Edit T M N e) (test : Enough T M (fun _ => True) e) :
    Valid T N (Star T e) := by
  rintro a (rfl|⟨b,t⟩) i
  · obtain ⟨b,c,p,q,t,_,_,l,r,w⟩ := test i
    exact ⟨b,c,p,q,t,.inr ⟨c,t⟩,.inr ⟨b,h.swap t⟩,
      (h.fixed _ (h.diff t).symm _).mpr l,
      (h.fixed _ (h.diff (h.swap t)).symm _).mpr r,w⟩
  · obtain ⟨p,l⟩ := h.present b
    exact ⟨b,e,p,p ^^ i,h.rotate t,.inr ⟨a,h.swap t⟩,.inl rfl,l,h.both _,
      by cases p <;> cases i <;> rfl⟩

theorem undo (h : Edit T M N e) (x : Greatest T M X) (y : Greatest T N Y)
    (safe : ∀ a, Y a → Star T e a → X a) : ∀ a, Y a → X a := by
  have ok : Valid T M (fun a => X a ∨ Y a) := by
    intro a e1 i
    by_cases t : X a
    · obtain ⟨b,c,p,q,w,l,r,v,u,s⟩ := x.ok a t i
      exact ⟨b,c,p,q,w,.inl l,.inl r,v,u,s⟩
    have ya := e1.resolve_left t
    obtain ⟨b,c,p,q,w,l,r,v,u,s⟩ := y.ok a ya i
    have bn : b ≠ e := by
      rintro rfl
      exact t (safe a ya (.inr ⟨c,h.swap (h.rotate w)⟩))
    have cn : c ≠ e := by
      rintro rfl
      exact t (safe a ya (.inr ⟨b,h.rotate (h.rotate w)⟩))
    exact ⟨b,c,p,q,w,.inr l,.inr r,(h.fixed _ bn _).mp v,(h.fixed _ cn _).mp u,s⟩
  exact fun a z => x.top _ ok a (.inr z)

theorem rise (h : Edit T M N e) (x : Greatest T M X) (y : Greatest T N Y) :
    (∃ a, Y a ∧ ¬X a) ↔
    Enough T M (fun _ => True) e ∧ ∃ a, Star T e a ∧ ¬X a := by
  constructor
  · rintro ⟨a,s,n⟩
    have live : Y e := by
      apply Classical.byContradiction
      intro miss
      have old : Valid T M Y := by
        intro v u i
        obtain ⟨b,c,p,q,t,l,r,w,z,k⟩ := y.ok v u i
        exact ⟨b,c,p,q,t,l,r,(h.fixed b (fun eq => miss (eq ▸ l)) _).mp w,
          (h.fixed c (fun eq => miss (eq ▸ r)) _).mp z,k⟩
      exact n (x.top _ old a s)
    refine ⟨raw h y.ok live,?_⟩
    apply Classical.byContradiction
    intro none
    exact n (undo h x y (fun b _ t => Classical.byContradiction
      fun no => none ⟨b,t,no⟩) a s)
  · rintro ⟨t,a,s,n⟩
    exact ⟨a,y.top _ (fill h t) a s,n⟩

end ParityStar
