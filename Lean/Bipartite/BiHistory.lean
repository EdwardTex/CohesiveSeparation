import BiLocal

namespace BiStream
open BiBoundary BiLoss Cone BlockTools ButterflyBlock
open TimeWire.Stream (two)
variable {R C : Type} {I G H : Mat R C} {x a i : R} {y b j k : C}

/- The geometric argument only needs losslessness along the prefix.
   A chain of cross profiles is needed at the final test. -/
inductive History (I : Mat R C) : Mat R C → Prop
  | base : History I I
  | step {G : Mat R C} {i j} : History I G → ¬G i j → intact G i j → History I (add G i j)

theorem History.inc (p : History I G) : ∀ i j, I i j → G i j := by
  induction p with
  | base => exact fun _ _ e => e
  | step _ _ _ ih => exact fun _ _ e => .inl (ih _ _ e)

theorem History.keeps (p : History I G) {A T} (q : closed I A T) : closed G A T := by
  induction p with
  | base => exact q
  | step _ _ h ih => exact h _ _ ih

theorem intactFlip (h : intact G x y) : intact (BiLoss.flip G) y x := by
  intro A T u
  have e := h T A ⟨u.2,u.1⟩
  rw [flipEdit]
  exact ⟨e.2,e.1⟩

theorem History.reverse (h : History I G) : History (BiLoss.flip I) (BiLoss.flip G) := by
  induction h with
  | base => exact .base
  | step _ m l ih => rw [←flipEdit]; exact .step ih m (intactFlip l)

def fork (G : Mat R C) (x : R) (y : C) :=
  ∃ i j k, cross G x y (i,j) ∧ cross G x y (i,k) ∧ j ≠ k

def wedge (G : Mat R C) (x : R) (y : C) :=
  fork G x y ∨ fork (BiLoss.flip G) y x

theorem wedgeCount (h : wedge G x y) : Many 2 (cross G x y) := by
  rcases h with ⟨i,j,k,p,q,e⟩|⟨j,i,a,p,q,e⟩
  · exact two p q (fun n => e (congrArg Prod.snd n))
  · exact two (e:=(i,j)) (f:=(a,j)) ⟨p.2.1,p.1,p.2.2⟩ ⟨q.2.1,q.1,q.2.2⟩
      (fun n => e (congrArg Prod.fst n))

theorem countWedge (c : chain G x y) (w : Many 2 (cross G x y)) : wedge G x y := by
  obtain ⟨⟨i,j⟩,p⟩ : ∃ z, cross G x y z := by obtain ⟨f,h,_⟩ := w; exact ⟨_,h 0⟩
  rcases branch c w p with ⟨k,n,q,r⟩|⟨a,n,q,r⟩
  · exact .inl ⟨i,j,k,p,⟨p.1,q,r⟩,n.symm⟩
  · exact .inr ⟨j,i,a,⟨p.2.1,p.1,p.2.2⟩,⟨p.2.1,q,r⟩,n.symm⟩

/- If only a middle cell of a fork is new, the spare row already
   completed a fork of the opposite orientation before this edit. -/
def oldArms (I G : Mat R C) (x : R) (y : C) :=
  ∀ i j, cross G x y (i,j) → I i y ∧ I x j

theorem oldArms.flip (p : oldArms I G x y) :
    oldArms (BiLoss.flip I) (BiLoss.flip G) y x :=
  fun i j q => And.symm (p j i ⟨q.2.1,q.1,q.2.2⟩)

theorem previousFork (s : spare G a b) (h : oldArms G (add G a b) x y)
    (d : fork (add G a b) x y) : wedge G x y := by
  obtain ⟨i,j,k,p,q,ne⟩ := d
  obtain ⟨u,v⟩ := h i j p
  have w := (h i k q).2
  have pivot {c : C} (e : i = a) (r : G x c) (t : G i c) : wedge G x y := by
    obtain ⟨z,n,_,l⟩ := s
    have zc : G z c := l c (e ▸ t)
    have zy : G z y := l y (e ▸ u)
    exact .inr ⟨c,i,z,⟨r,u,t⟩,⟨r,zy,zc⟩,fun g => n (g.symm.trans e)⟩
  rcases p.2.2 with e|e <;> rcases q.2.2 with f|f
  · exact .inl ⟨i,j,k,⟨u,v,e⟩,⟨u,w,f⟩,ne⟩
  · exact pivot f.1 v e
  · exact pivot e.1 w f
  · exact (ne (e.2.trans f.2.symm)).elim

theorem rewind (p : History I G) (arms : oldArms I G x y) (d : wedge G x y) :
    wedge I x y := by
  induction p with
  | base => exact d
  | @step H a b p m s ih =>
    have earlier : oldArms I H x y := fun i j q =>
      arms _ _ ⟨.inl q.1,.inl q.2.1,.inl q.2.2⟩
    have last : oldArms H (add H a b) x y := fun i j q =>
      ⟨p.inc _ _ (arms i j q).1,p.inc _ _ (arms i j q).2⟩
    apply ih earlier
    obtain ⟨l,r⟩ := (backups m).mp s
    rcases d with f|f
    · exact previousFork l last f
    · have a := last.flip
      rw [←flipEdit] at a f
      exact Or.symm (previousFork r a f)

/- On a new incident arm, either two common neighbors suffice or the
   unique common neighbor points to a second pair query. -/
def scan (I G : Mat R C) (x : R) (y : C) :=
  ∃ i, G i y ∧ ¬ I i y ∧ (Many 2 (common G x i) ∨
    ∃ j, common G x i j ∧ Many 2 (common (BiLoss.flip G) y j))

theorem scanSound (p : scan I G x y) : wedge G x y := by
  rcases p with ⟨i,u,_,⟨f,h,n⟩|⟨j,v,f,h,n⟩⟩
  · exact .inl ⟨i,f 0,f 1,⟨u,h 0⟩,⟨u,h 1⟩,fun e =>
      (by decide : (0:Fin 2) ≠ 1) (n _ _ e)⟩
  · exact .inr ⟨j,f 0,f 1,⟨v.1,h 0⟩,⟨v.1,h 1⟩,fun e =>
      (by decide : (0:Fin 2) ≠ 1) (n _ _ e)⟩

theorem scanComplete (c : chain G x y) (w : Many 2 (cross G x y))
    (p : cross G x y (i,j)) (n : ¬ I i y) : scan I G x y := by
  refine ⟨i,p.1,n,?_⟩
  rcases branch c w p with ⟨k,e,u,v⟩|⟨a,e,u,v⟩
  · exact .inl (two p.2 ⟨u,v⟩ e.symm)
  · exact .inr ⟨j,p.2,two ⟨p.1,p.2.2⟩ ⟨u,v⟩ e.symm⟩

theorem bornLookup (p : History I G) (m : ¬G x y) (c : chain G x y) :
    atLevel (add G x y) 2 x y ↔
    Many 2 (cross I x y) ∨ scan I G x y ∨ scan (BiLoss.flip I) (BiLoss.flip G) y x := by
  rw [newCell m c]
  constructor
  · intro w
    by_cases u : scan I G x y
    · exact .inr (.inl u)
    by_cases v : scan (BiLoss.flip I) (BiLoss.flip G) y x
    · exact .inr (.inr v)
    have f : Many 2 (cross (BiLoss.flip G) y x) :=
      wedgeCount (Or.symm (countWedge c w))
    refine .inl (wedgeCount (rewind p ?_ (countWedge c w)))
    intro i j q
    exact ⟨Classical.byContradiction fun n => u (scanComplete c w q n),
      Classical.byContradiction fun n => v (scanComplete (flipChain c) f
        (i:=j) (j:=i) ⟨q.2.1,q.1,q.2.2⟩ n)⟩
  · rintro (w|u|v)
    · apply mono _ w
      exact fun _ e => ⟨p.inc _ _ e.1,p.inc _ _ e.2.1,p.inc _ _ e.2.2⟩
    · exact wedgeCount (scanSound u)
    · exact wedgeCount (Or.symm (scanSound v))
end BiStream
