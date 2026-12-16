import Std

namespace EventStar

-- E is the set of present pairs. T lists triangles in every order.
variable {E : Type} {T : E → E → E → Prop} {D X Y : E → Prop} {e : E}

structure Tri (T : E → E → E → Prop) : Prop where
  rotate : ∀ {a b c}, T a b c → T b c a
  swap : ∀ {a b c}, T a b c → T a c b
  diff : ∀ {a b c}, T a b c → a ≠ b

-- D marks multiplicity at least two. Two different unordered
-- completions or a repeated completion suffice at quota two.
def Enough (T : E → E → E → Prop) (D X : E → Prop) (a : E) :=
  ∃ b c, T a b c ∧ X b ∧ X c ∧
    (D b ∨ D c ∨ ∃ f g, T a f g ∧ X f ∧ X g ∧ f ≠ b ∧ f ≠ c)

def Valid (T : E → E → E → Prop) (D X : E → Prop) :=
  ∀ a, X a → Enough T D X a

structure Greatest (T : E → E → E → Prop) (D X : E → Prop) : Prop where
  ok : Valid T D X
  top : ∀ Z, Valid T D Z → ∀ a, Z a → X a

def Star (T : E → E → E → Prop) (e a : E) := a = e ∨ ∃ b, T e a b
def bump (D : E → Prop) (e a : E) := D a ∨ a = e

theorem raw (h : Tri T) (v : Valid T (bump D e) Y) (u : Y e) :
    Enough T D (fun _ => True) e := by
  obtain ⟨b,c,t,_,_,r⟩ := v e u
  refine ⟨b,c,t,trivial,trivial,?_⟩
  rcases r with (p | p) | (p | p) | ⟨f,g,s,_,_,i,j⟩
  · exact .inl p
  · exact False.elim (h.diff t p.symm)
  · exact .inr (.inl p)
  · exact False.elim (h.diff (h.swap t) p.symm)
  · exact .inr (.inr ⟨f,g,s,trivial,trivial,i,j⟩)

theorem fill (h : Tri T) (u : Enough T D (fun _ => True) e) :
    Valid T (bump D e) (Star T e) := by
  intro a ha
  rcases ha with rfl | ⟨b,s⟩
  · obtain ⟨b,c,t,_,_,r⟩ := u
    refine ⟨b,c,t,.inr ⟨c,t⟩,.inr ⟨b,h.swap t⟩,?_⟩
    rcases r with p | p | ⟨f,g,s,_,_,i,j⟩
    · exact .inl (.inl p)
    · exact .inr (.inl (.inl p))
    · exact .inr (.inr ⟨f,g,s,.inr ⟨g,s⟩,.inr ⟨f,h.swap s⟩,i,j⟩)
  · exact ⟨b,e,h.rotate s,.inr ⟨a,h.swap s⟩,.inl rfl,.inr (.inl (.inr rfl))⟩

-- If no receiver touching the edit needs repair, the entire
-- post-solution can be united with the old solution before the edit.
theorem undo (h : Tri T) (x : Greatest T D X) (v : Valid T (bump D e) Y)
    (safe : ∀ a, Y a → Star T e a → X a) : ∀ a, Y a → X a := by
  have aux : Valid T D (fun a => X a ∨ Y a) := by
    intro a ha
    by_cases p : X a
    · obtain ⟨b,c,t,i,j,r⟩ := x.ok a p
      refine ⟨b,c,t,.inl i,.inl j,?_⟩
      rcases r with q | q | ⟨f,g,s,k,l,m,n⟩
      · exact .inl q
      · exact .inr (.inl q)
      · exact .inr (.inr ⟨f,g,s,.inl k,.inl l,m,n⟩)
    have ya := ha.resolve_left p
    obtain ⟨b,c,t,i,j,r⟩ := v a ya
    refine ⟨b,c,t,.inr i,.inr j,?_⟩
    rcases r with (q | rfl) | (q | rfl) | ⟨f,g,s,k,l,m,n⟩
    · exact .inl q
    · exact False.elim (p (safe a ya (.inr ⟨c,h.swap (h.rotate t)⟩)))
    · exact .inr (.inl q)
    · exact False.elim (p (safe a ya (.inr ⟨b,h.rotate (h.rotate t)⟩)))
    · exact .inr (.inr ⟨f,g,s,.inr k,.inr l,m,n⟩)
  exact fun a ya => x.top _ aux a (.inr ya)

theorem rise (h : Tri T) (x : Greatest T D X) (y : Greatest T (bump D e) Y) :
    (∃ a, Y a ∧ ¬X a) ↔
    Enough T D (fun _ => True) e ∧ ∃ a, Star T e a ∧ ¬X a := by
  constructor
  · rintro ⟨a,ya,n⟩
    have ye : Y e := by
      apply Classical.byContradiction
      intro miss
      have v : Valid T D Y := by
        intro z yz
        obtain ⟨b,c,t,i,j,r⟩ := y.ok z yz
        refine ⟨b,c,t,i,j,?_⟩
        rcases r with (p | rfl) | (p | rfl) | p
        · exact .inl p
        · exact False.elim (miss i)
        · exact .inr (.inl p)
        · exact False.elim (miss j)
        · exact .inr (.inr p)
      exact n (x.top _ v a ya)
    refine ⟨raw h y.ok ye,?_⟩
    apply Classical.byContradiction
    intro none
    exact n (undo h x y.ok (fun b _ s => Classical.byContradiction
      fun nb => none ⟨b,s,nb⟩) a ya)
  · rintro ⟨rawOK,a,s,n⟩
    exact ⟨a,y.top _ (fill h rawOK) a s,n⟩

end EventStar
