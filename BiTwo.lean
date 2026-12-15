import BiBoundary
import TimeWire

namespace BiBoundary
open DeltaFamily BiLoss ButterflyBlock Cone BlockTools
open TimeWire.Stream (two other)
variable {R C : Type} {G : Mat R C} {x i z : R} {y j d : C}

def cross (G : Mat R C) (x : R) (y : C) (p : R × C) :=
  G p.1 y ∧ G x p.2 ∧ G p.1 p.2
def chain (G : Mat R C) (x : R) (y : C) :=
  ∀ p q, cross G x y p → cross G x y q → G p.1 q.2 ∨ G q.1 p.2
def enough (G : Mat R C) (x : R) := ∃ j, G x j ∧ Many 2 (fly G x j)

theorem mirror {k} : atLevel (BiLoss.flip G) k j i ↔ atLevel G k i j := by
  have h {A B : Type} {H : Mat A B} {a b} (m : atLevel H k a b) :
      atLevel (BiLoss.flip H) k b a := by
    obtain ⟨D,g,l⟩ := m
    refine ⟨BiLoss.flip D,⟨fun _ _ p => g.1 _ _ p,?_⟩,l⟩
    intro u v p
    apply push Prod.swap (by intro a b e; exact congrArg Prod.swap e) _ (g.2 v u p)
    exact fun _ f => ⟨f.2.1,f.1,f.2.2.2.1,f.2.2.1,f.2.2.2.2⟩
  exact ⟨fun m => h m,fun m => h m⟩

theorem rich (a : x ≠ z) (s : DeltaFamily.sub (G x) (G z)) (b : G x j)
    (t : Many 2 (fun c => G x c ∧ j ≠ c)) {u v} (l : u = x ∨ u = z) (r : G x v) :
    atLevel G 2 u v := by
  refine rectangle (L:=fun i => i = x ∨ i = z) (T:=G x) (x:=x) (y:=j) ?_
    (.inl rfl) b l r ?_
  · rintro _ _ (rfl|rfl) h
    · exact h
    · exact s _ h
  · exact push (fun c => (z,c)) (by simp) (fun _ e => ⟨.inr rfl,e.1,a,e.2⟩) t

theorem wide (s : spare G x y) (h : enough G x) (p : G x j) : atLevel G 2 x j := by
  obtain ⟨z,n,_,d⟩ := s
  obtain ⟨b,l,w⟩ := h
  by_cases t : Many 2 (fun c => G x c ∧ b ≠ c)
  · exact rich n.symm d l t (.inl rfl) p
  obtain ⟨f,m,inj⟩ := w
  let c := (f 0).2
  have eq : ∀ v, G x v → b ≠ v → c = v := by
    intro v u q
    exact Classical.byContradiction fun r =>
      t (two ⟨(m 0).2.2.1,(m 0).2.1⟩ ⟨u,q⟩ r)
  let L := fun a => G a b ∧ G a c
  refine rectangle (L:=L) (T:=G x) (x:=x) (y:=b) ?_ ⟨l,(m 0).2.2.1⟩ l
    ⟨l,(m 0).2.2.1⟩ p ⟨f,?_,inj⟩
  · intro a v e u
    by_cases q : b = v
    · exact q ▸ e.1
    · exact eq v u q ▸ e.2
  · intro i
    have h := m i
    exact ⟨⟨h.2.2.2.1,(eq _ h.2.2.1 h.2.1).symm ▸ h.2.2.2.2⟩,h.2.2.1,h.1,h.2.1⟩

theorem branch (a : chain G x y) (h : Many 2 (cross G x y)) (p : cross G x y (i,j)) :
    (∃ b, b ≠ j ∧ G x b ∧ G i b) ∨ (∃ b, b ≠ i ∧ G b y ∧ G b j) := by
  obtain ⟨⟨u,v⟩,q,n⟩ := other (i,j) h
  have e := a _ _ p q
  simp only [cross,Prod.mk.injEq] at *
  grind

theorem inner (m : ¬ G x y) (s : spare G x y) (p : cross G x y (i,j))
    (r : ∃ b, b ≠ j ∧ G x b ∧ G i b) : atLevel G 2 i j := by
  obtain ⟨z,n,t,l⟩ := s
  obtain ⟨v,e,f,g⟩ := r
  have a : i ≠ x := fun u => m (u ▸ p.1)
  have b : i ≠ z := fun u => t (u ▸ p.1)
  apply rectangle (L:=fun u => u = i ∨ u = x ∨ u = z) (T:=fun w => w = j ∨ w = v)
    (x:=i) (y:=j) _ (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
  · exact two (e:=(x,v)) (f:=(z,v)) ⟨.inr (.inl rfl),.inr rfl,a,e.symm⟩
      ⟨.inr (.inr rfl),.inr rfl,b,e.symm⟩ (fun q => n (congrArg Prod.fst q).symm)
  · rintro _ _ (rfl|rfl|rfl) (rfl|rfl)
    · exact p.2.2
    · exact g
    · exact p.2.1
    · exact f
    · exact l _ p.2.1
    · exact l _ f

theorem arm (m : ¬G x y) (p : cross G x y (i,j))
    (r : ∃ b, b ≠ j ∧ G x b ∧ G i b) :
    atLevel (add G x y) 2 x j ∧ atLevel (add G x y) 2 i y := by
  obtain ⟨v,e,f,g⟩ := r
  have a : x ≠ i := fun u => m (u.symm ▸ p.1)
  have b : y ≠ j := fun u => m (u.symm ▸ p.2.1)
  let T := fun w => w = j ∨ w = v ∨ w = y
  have all : ∀ u w, (u = x ∨ u = i) → T w → add G x y u w := by
    rintro _ _ (rfl|rfl) (rfl|rfl|rfl)
    · exact .inl p.2.1
    · exact .inl f
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl p.2.2
    · exact .inl g
    · exact .inl p.1
  have count : Many 2 (fun z : R × C => (z.1 = x ∨ z.1 = i) ∧ T z.2 ∧ x ≠ z.1 ∧ j ≠ z.2) :=
    two (e:=(i,v)) (f:=(i,y)) ⟨.inr rfl,.inr (.inl rfl),a,e.symm⟩
      ⟨.inr rfl,.inr (.inr rfl),a,b.symm⟩ (fun h => m ((show v = y from congrArg Prod.snd h) ▸ f))
  exact ⟨rectangle all (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl) count,
         rectangle all (.inl rfl) (.inl rfl) (.inr rfl) (.inr (.inr rfl)) count⟩

theorem rowTest (h : atLevel G 2 x j) : enough G x :=
  ⟨j,levelGood.1 _ _ h,mono (fun _ t => flySub levelGood.1 t) (levelGood.2 _ _ h)⟩

theorem decision (m : ¬ G x y) (a : chain G x y) (b : intact G x y) :
    gain G x y 2 ↔ Many 2 (cross G x y) ∧ ¬ (enough G x ∧ enough (BiLoss.flip G) y) := by
  obtain ⟨l,r⟩ := (backups m).mp b
  constructor
  · intro h
    obtain ⟨f,i,j,⟨p,c,d⟩,n⟩ := necessary h
    have w : Many 2 (cross G x y) := by
      apply mono _ f
      rintro z ⟨u,v,t,g,e⟩
      exact ⟨g.resolve_right (fun q => u q.1.symm),t.resolve_right (fun q => v q.2.symm),
        e.resolve_right (fun q => u q.1.symm)⟩
    refine ⟨w,?_⟩
    rintro ⟨s,t⟩
    apply n
    rcases c with h|c
    · subst i
      exact wide l s p
    rcases d with h|d
    · subst j
      exact mirror.mp (wide r t p)
    have q : cross G x y (i,j) := ⟨c,d,p⟩
    rcases branch a w q with u|u
    · exact inner m l q u
    · exact mirror.mp (inner (G:=BiLoss.flip G) m r ⟨d,c,p⟩ u)
  · rintro ⟨w,n⟩
    have step : ∀ p, cross G x y p → gain G x y 2 := by
      rintro ⟨i,j⟩ p
      have z : atLevel (add G x y) 2 x j ∧ atLevel (add G x y) 2 i y := by
        rcases branch a w p with u|u
        · exact arm m p u
        · have t := arm (G:=BiLoss.flip G) (i:=j) (j:=i) m ⟨p.2.1,p.1,p.2.2⟩ u
          have eq : add (BiLoss.flip G) y x = BiLoss.flip (add G x y) := by
            funext c d
            simp only [add,BiLoss.flip,and_comm]
          rw [eq] at t
          exact ⟨mirror.mp t.2,mirror.mp t.1⟩
      by_cases q : atLevel G 2 x j
      · exact ⟨i,y,p.1,z.2,fun g => n ⟨rowTest q,rowTest (mirror.mpr g)⟩⟩
      · exact ⟨x,j,p.2.1,z.1,q⟩
    obtain ⟨f,h,_⟩ := w
    exact step _ (h 0)

def few (H : Mat R C) (x : R) (y : C) :=
  ∀ A B D E, (∃ T, born H x y A T) → (∃ T, born H x y B T) →
    (∃ T, born H x y D T) → (∃ T, born H x y E T) →
    A = B ∨ A = D ∨ A = E ∨ B = D ∨ B = E ∨ D = E

theorem pairRow {H : Mat R C} (m : H x y) (a : H i y) :
    born H x y (rows H (fun j => H x j ∧ H i j)) (fun j => H x j ∧ H i j) :=
  ⟨⟨rfl,antisym (fun _ p _ q => q _ p)
    (fun _ p => ⟨p x (fun _ u => u.1),p i (fun _ u => u.2)⟩)⟩,
    fun _ p => p.1,m,a⟩

theorem nested (h : few (add G x y) x y) : chain G x y := by
  rintro ⟨a,b⟩ ⟨u,v⟩ ⟨p,q,t⟩ ⟨d,e,f⟩
  change G a y at p
  change G x b at q
  change G u y at d
  change G x v at e
  apply Classical.byContradiction
  intro no
  let H := add G x y
  have key : H x y := .inr ⟨rfl,rfl⟩
  have n : ¬H a v := fun j => no (.inl (j.resolve_right (fun g => no (.inl (g.1.symm ▸ e)))))
  have l : ¬H u b := fun j => no (.inr (j.resolve_right (fun g => no (.inr (g.1.symm ▸ q)))))
  let A := rows H (H x)
  let B := rows H (fun j => H x j ∧ H a j)
  let D := rows H (fun j => H x j ∧ H u j)
  let E := BiLoss.flip H y
  have va : ¬ A a := fun r => n (r _ (.inl e))
  have vu : ¬ A u := fun r => l (r _ (.inl q))
  have ba : B a := fun _ h => h.2
  have bu : ¬ B u := fun r => l (r _ ⟨.inl q,.inl t⟩)
  have du : D u := fun _ h => h.2
  have da : ¬ D a := fun r => n (r _ ⟨.inl e,.inl f⟩)
  have ea : E a := .inl p
  have eu : E u := .inl d
  rcases h A B D E ⟨_,top key⟩ ⟨_,pairRow key (.inl p)⟩
    ⟨_,pairRow key (.inl d)⟩ ⟨_,bottom key⟩ with w|w|w|w|w|w
  · exact va (w.symm ▸ ba)
  · exact vu (w.symm ▸ du)
  · exact va (w.symm ▸ ea)
  · exact bu (w.symm ▸ du)
  · exact bu (w.symm ▸ eu)
  · exact da (w.symm ▸ ea)

theorem threeBirths (m : ¬ G x y) (a : few (add G x y) x y) (b : intact G x y) :
    gain G x y 2 ↔ Many 2 (cross G x y) ∧ ¬ (enough G x ∧ enough (BiLoss.flip G) y) :=
  decision m (nested a) b
end BiBoundary
