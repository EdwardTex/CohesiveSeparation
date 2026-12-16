import FivePrune

namespace FiveTrace
open BlendScale BlendUnit RelayJoin FiveRead FivePrune
variable {V : Type} {A P : SetE V} {B E e : Edge V}

-- Only two kinds of old support need to be reconstructed.
structure Transfer (A : SetE V) (B E : Edge V) (P : SetE V) : Prop where
  includeOld : ∀ f, survivors A E f → P f
  double : ∀ f g h, facets B g → facets B h → tri f g h → hits P f
  single : ∀ f g h, facets B g → survivors A E h → tri f g h → hits P f

theorem recover (site : Site A B E) (t : Transfer A B E P)
    (k : kept (put A E) e) : hits P e := by
  obtain ⟨f,g,u,v,r⟩ := (stable _ e k).2
  rcases split site _ u with a|a <;> rcases split site _ v with b|b
  · exact t.double e f g a b r
  · exact t.single e f g a b r
  · exact t.single e g f b a (flip r)
  · exact ⟨f,g,t.includeOld _ a,t.includeOld _ b,r⟩

theorem unpaid (site : Site A B E) (t : Transfer A B E P)
    (enabled : kept (put A E) E) (no : ¬hits P e) :
    ¬survivors A E e ∧ ¬facets B e := by
  exact ⟨fun h => no (recover site t (surviving _ h).2.2),
    fun h => no (recover site t (complete site _ h enabled))⟩

-- A backup chosen inside the old greatest set cannot be rejected.
theorem missingMain (site : Site A B E) (t : Transfer A B E P)
    (no : ¬hits P e) (main : Edge V) (m : facets B main) (a : A main)
    (choice : kept A main → kept A e) : missing A B main :=
  ⟨m,a,fun k => no (recover site t (preserve (choice k)))⟩

-- Exact trace semantics for a triangle: all three pair contacts need a
-- bit for their intersection off X, but here at most one bit can be true.
def trace (X e : Edge V) : Edge V := fun v => X v ∧ e v
def meets (e f : Edge V) := ∃ v, e v ∧ f v
def other (X e f : Edge V) := ∃ v, ¬X v ∧ e v ∧ f v

theorem contact (X f g : Edge V) :
    meets f g ↔ meets (trace X f) (trace X g) ∨ other X f g := by
  constructor
  · rintro ⟨v,a,b⟩
    by_cases d : X v
    · exact .inl ⟨v,⟨d,a⟩,d,b⟩
    · exact .inr ⟨v,d,a,b⟩
  · rintro (⟨v,a,b⟩|⟨v,_,a,b⟩)
    · exact ⟨v,a.2,b.2⟩
    · exact ⟨v,a,b⟩

theorem compress (X f g : Edge V) (inside : ∀ v, e v → X v) :
    tri e f g ↔ meets e (trace X f) ∧
      (meets (trace X f) (trace X g) ∨ other X f g) ∧ meets e (trace X g) ∧
      ¬∃ v, e v ∧ trace X f v ∧ trace X g v := by
  constructor
  · rintro ⟨⟨v,a,b⟩,d,⟨w,h,k⟩,n⟩
    exact ⟨⟨v,a,inside v a,b⟩,(contact X f g).mp d,⟨w,h,inside w h,k⟩,
      fun ⟨i,r,s,t⟩ => n ⟨i,r,s.2,t.2⟩⟩
  · rintro ⟨⟨v,a,b⟩,d,⟨w,h,k⟩,n⟩
    exact ⟨⟨v,a,b.2⟩,(contact X f g).mpr d,⟨w,h,k.2⟩,
      fun ⟨i,r,s,t⟩ => n ⟨i,r,⟨inside _ r,s⟩,inside _ r,t⟩⟩

end FiveTrace
