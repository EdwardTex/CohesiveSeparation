import BiBoundary

namespace BiBoundary
open ButterflyBlock BiLoss Cone BlockTools
variable {R C : Type} {G : Mat R C} {x i : R} {y j : C} {k : Nat}

/- Copy a complete surviving row into any row covering it. A witness
   using the destination row can use the original row instead. -/
theorem clone (h : ∀ j, G x j → atLevel G k x j)
    (d : DeltaFamily.sub (G x) (G i)) (p : G x j) : atLevel G k i j := by
  let X : Mat R C := fun a b => atLevel G k a b ∨ (a = i ∧ G x b)
  have grow : ∀ a b, atLevel G k a b → X a b := fun _ _ t => .inl t
  have inc : ∀ a b, X a b → G a b := by
    rintro a b (u|⟨rfl,u⟩)
    · exact levelGood.1 _ _ u
    · exact d _ u
  refine ⟨X,⟨inc,?_⟩,.inr ⟨rfl,p⟩⟩
  rintro a b (q|⟨rfl,q⟩)
  · exact mono (fun _ t => flySub grow t) (levelGood.2 _ _ q)
  · apply push (fun z : R × C => (exch x a z.1,z.2)) _ _ (levelGood.2 _ _ (h b q))
    · intro v w e
      have t := congrArg (fun z : R × C => (exch x a z.1,z.2)) e
      simpa only [twice] using t
    · rintro ⟨u,v⟩ ⟨n,m,g,s,t⟩
      change x ≠ u at n
      have w : X a v := .inr ⟨rfl,levelGood.1 _ _ g⟩
      by_cases e : u = a
      · subst u
        have r : exch x a a = x := by unfold exch; grind
        exact ⟨by simpa only [r] using n.symm,m,w,
          show X (exch x a a) b from r.symm ▸ grow _ _ (h _ q),
          show X (exch x a a) v from r.symm ▸ grow _ _ g⟩
      · have r : exch x a u = u := by unfold exch; grind
        exact ⟨by simpa only [r] using Ne.symm e,m,w,
          show X (exch x a u) b from r.symm ▸ grow _ _ s,
          show X (exch x a u) v from r.symm ▸ grow _ _ t⟩

theorem minimum (u : singleBirth (add G x y) x y) :
    gain G x y k ↔ Many k (fly (add G x y) x y) ∧
    ¬ ((∀ j, G x j → atLevel G k x j) ∧ (∀ i, G i y → atLevel G k i y)) := by
  rw [one u]
  have b := (unique (show add G x y x y from .inr ⟨rfl,rfl⟩)).mp u
  constructor
  · rintro ⟨w,i,j,⟨p,l,r⟩,n⟩
    refine ⟨w,?_⟩
    rintro ⟨t,s⟩
    rcases r with e|r
    · subst j
      exact n (s i p)
    rcases l with e|l
    · subst i
      exact n (t j p)
    by_cases q : i = x
    · subst i
      exact n (t j p)
    exact n (clone t (fun z e => (b i z (.inl l) (.inl e)).resolve_right (fun g => q g.1)) r)
  · rintro ⟨w,n⟩
    refine ⟨w,Classical.byContradiction fun no => n ?_⟩
    have live : ∀ i j, oldPart G x y i j → atLevel G k i j :=
      fun i j t => Classical.byContradiction fun v => no ⟨i,j,t,v⟩
    exact ⟨fun j p => live x j ⟨p,.inl rfl,.inr p⟩,
           fun i p => live i y ⟨p,.inr p,.inl rfl⟩⟩

theorem inserted (u : singleBirth (add G x y) x y) :
    atLevel (add G x y) k x y ↔ Many k (fly (add G x y) x y) := by
  have a : add G x y x y := .inr ⟨rfl,rfl⟩
  constructor
  · rintro ⟨D,d,p⟩
    exact mono (fun _ f => flySub d.1 f) (d.2 _ _ p)
  · intro w
    exact rectangle (L:=BiLoss.flip (add G x y) y) (T:=add G x y x)
      ((unique a).mp u) a a a a (mono (fun _ f => ⟨f.2.2.2.1,f.2.2.1,f.1,f.2.1⟩) w)

theorem full (u : singleBirth (add G x y) x y)
    (lo : Many k (fly (add G x y) x y)) (hi : ¬ Many (k+1) (fly (add G x y) x y)) :
    (∃ t, gain G x y t) ↔
    ¬ ((∀ j, G x j → atLevel G k x j) ∧ (∀ i, G i y → atLevel G k i y)) := by
  have down {t : Nat} (l : t ≤ k) (i j) (p : atLevel G k i j) : atLevel G t i j := by
    obtain ⟨D,d,e⟩ := p
    exact ⟨_,⟨d.1,fun a b f => weaken l (d.2 _ _ f)⟩,e⟩
  constructor
  · rintro ⟨t,g⟩ ⟨a,b⟩
    obtain ⟨w,n⟩ := (minimum u).mp g
    have lt : t ≤ k := Nat.le_of_not_gt fun q => hi (weaken q w)
    exact n ⟨fun j h => down lt _ _ (a j h),fun i h => down lt _ _ (b i h)⟩
  · exact fun h => ⟨k,(minimum u).mpr ⟨lo,h⟩⟩
end BiBoundary
