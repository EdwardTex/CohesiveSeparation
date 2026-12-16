import TwinWing
import FaceBranch

namespace TwinWingRaw
open TwinWing ButterflyBlock BiLoss BiBoundary Cone BlockTools
variable {R C : Type} {G H : Mat R C} {x i : R} {y j : C} {k : Nat}

def full (G : Mat R C) (x : R) (y : C) (a : R) :=
  a ≠ x ∧ G a = add G x y x

theorem supply (t : twins (add G x y) x k) : Many k (full G x y) := by
  refine mono ?_ t
  rintro a ⟨n,h⟩
  refine ⟨n,Eq.trans ?_ h⟩
  exact funext fun b => propext ⟨Or.inl,fun p => p.resolve_right (fun e => n e.1)⟩

theorem others {P : R → Prop} (t : Many (k+2) P) (a : R) :
    Many (k+1) (fun z => z ≠ a ∧ P z) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,h,f⟩ := FaceBranch.shortlist bad
  have l := bound (xs:=a::L) t (fun z p => List.mem_cons.mpr
    (Classical.or_iff_not_imp_left.mpr fun n => f z ⟨n,p⟩))
  simp only [List.length_cons] at l
  omega

theorem twice (h : ¬G x y) (t : Many (k+2) (full G x y))
    (d : ∀ b, G x b → ∃ c, G x c ∧ b ≠ c)
    (s : around (add G x y) x y i j) (p : G i j) : atLevel G (k+2) i j := by
  have row : ∀ a, full G x y a → ∀ b, G x b → G a b :=
    fun _ z b e => by rw [z.2]; exact Or.inl e
  have col : ∀ a, full G x y a → G a y :=
    fun _ z => by rw [z.2]; exact .inr ⟨rfl,rfl⟩
  by_cases e : i=x
  · subst i
    obtain ⟨b,q,n⟩ := d _ p
    exact rectangle (L:=fun a => a=x ∨ full G x y a) (T:=G x) (x:=x) (y:=j)
      (by rintro _ _ (rfl|z) u; exact u; exact row _ z _ u)
      (.inl rfl) p (.inl rfl) p
      (push (fun a => (a,b)) (by simp) (fun _ z => ⟨.inr z,q,z.1.symm,n⟩) t)
  obtain ⟨a,b,f,l,r⟩ := s
  obtain rfl := l.resolve_left e
  have b0 : G x b := f.2.2.1.resolve_right (fun w => f.2.1 w.2.symm)
  have u : G i y := f.2.2.2.1.resolve_right (fun w => e w.1)
  have v : G i b := f.2.2.2.2.resolve_right (fun w => e w.1)
  by_cases m : full G x y i
  · have ot := others t i
    obtain ⟨c,z,n⟩ := d _ b0
    obtain ⟨g,a,_⟩ := others t i
    have rep := a 0
    have q : Many (k+1) (fun t : R × C => full G x y t.1 ∧ i ≠ t.1 ∧ t.2=b) :=
      push (fun t => (t,b)) (by simp) (fun _ w => ⟨w.2,w.1.symm,rfl⟩) ot
    refine rectangle (L:=full G x y) (T:=add G x y x) (x:=i) (y:=y)
      (fun _ _ w s => by rw [w.2]; exact s) m (.inr ⟨rfl,rfl⟩) m ?_ ?_
    · rw [← m.2]; exact p
    have big := addOne (g 0,c) q (fun w => n w.2.2.symm)
    apply mono _ big
    rintro _ (rfl|⟨a',b',c'⟩)
    · exact ⟨rep.2,.inl z,rep.1.symm,fun o => h (o.symm ▸ z)⟩
    exact ⟨a',.inl (c'.symm ▸ b0),b',fun o => h ((o.trans c').symm ▸ b0)⟩
  exact rectangle (L:=fun z => z=i ∨ full G x y z) (T:=fun w => w=y ∨ w=b)
    (x:=i) (y:=y) (by
      rintro _ _ (rfl|w) (rfl|rfl)
      · exact u
      · exact v
      · exact col _ w
      exact row _ w _ b0)
    (.inl rfl) (.inl rfl) (.inl rfl) r
    (push (fun z => (z,b)) (by simp)
      (fun _ w => ⟨.inr w,.inr rfl,fun o => m (o.symm ▸ w),f.2.1⟩) t)

theorem global (h : ¬G x y) (t : twins (add G x y) x (k+2)) :
    gain G x y (k+2) ↔ ∃ b, G x b ∧ ∀ c, G x c → b=c := by
  constructor
  · intro p
    obtain ⟨_,i,j,g,w,n⟩ := boundary p
    obtain ⟨a,b,f,ab⟩ := w
    have d : G x b := f.2.2.1.resolve_right (fun w => f.2.1 w.2.symm)
    refine ⟨b,d,fun c r => ?_⟩
    apply Classical.byContradiction
    intro ne
    apply n
    refine twice h (supply t) ?_ ⟨a,b,f,ab⟩ g
    intro l _
    by_cases e : l=b
    · exact ⟨c,r,by rw [e]; exact ne⟩
    exact ⟨b,d,e⟩
  rintro ⟨b,d,l⟩
  have n : y ≠ b := fun e => h (e.symm ▸ d)
  have q : add G x y x y := .inr ⟨rfl,rfl⟩
  refine ⟨x,b,d,?_,?_⟩
  · exact rectangle (L:=fun a => add G x y a = add G x y x)
      (T:=add G x y x) (x:=x) (y:=y) (fun _ _ e p => by rw [e]; exact p)
      rfl q rfl (.inl d) (push (fun a => (a,b)) (by simp)
        (fun _ z => ⟨z.2,.inl d,z.1.symm,n⟩) t)
  intro r
  obtain ⟨f,u,_⟩ := levelGood.2 _ _ r
  exact (u 0).2.1 (l _ (levelGood.1 _ _ (u 0).2.2.1))

end TwinWingRaw
