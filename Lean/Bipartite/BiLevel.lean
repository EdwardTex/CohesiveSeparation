import BiStreamScan

/- Exact support-two edit, including the identity of the unique changed
   old cell when there is one. No finiteness assumption is needed. -/
namespace BiStream
open BiBoundary BiLoss Cone BlockTools ButterflyBlock
open TimeWire.Stream (two)
variable {R C : Type} {G : Mat R C} {x a i : R} {y b j k : C}

theorem flipEdit (G : Mat R C) (x : R) (y : C) :
    add (BiLoss.flip G) y x = BiLoss.flip (add G x y) := by
  funext c r; simp only [add,BiLoss.flip,and_comm]

theorem flipChain (h : chain G x y) : chain (BiLoss.flip G) y x := by
  rintro ⟨j,i⟩ ⟨b,a⟩ u v
  exact h (a,b) (i,j) ⟨v.2.1,v.1,v.2.2⟩ ⟨u.2.1,u.1,u.2.2⟩

theorem insideLevel (m : ¬G x y) (l : spare G x y)
    (r : spare (BiLoss.flip G) y x) (h : chain G x y)
    (w : Many 2 (cross G x y)) (p : cross G x y (i,j)) :
    atLevel G 2 i j ∧ atLevel (add G x y) 2 x j ∧ atLevel (add G x y) 2 i y := by
  rcases branch h w p with t|t
  · exact ⟨inner m l p t,arm m p t⟩
  · have q : cross (BiLoss.flip G) y x (j,i) := ⟨p.2.1,p.1,p.2.2⟩
    have z := arm (G:=BiLoss.flip G) m q t
    rw [flipEdit] at z
    exact ⟨mirror.mp (inner (G:=BiLoss.flip G) m r q t),mirror.mp z.2,mirror.mp z.1⟩

theorem newCell (m : ¬G x y) (h : chain G x y) :
    atLevel (add G x y) 2 x y ↔ Many 2 (cross G x y) := by
  constructor
  · intro e
    apply mono _ (mono (fun _ t => flySub levelGood.1 t) (levelGood.2 _ _ e))
    rintro z ⟨u,v,t,g,d⟩
    exact ⟨g.resolve_right (fun q => u q.1.symm),t.resolve_right (fun q => v q.2.symm),
      d.resolve_right (fun q => u q.1.symm)⟩
  · intro w
    have make {A B : Type} {D : Mat A B} {s u : A} {t j v : B}
        (n : ¬D s t) (p : cross D s t (u,j)) (d : v ≠ j) (c : D s v) (b : D u v) :
        atLevel (add D s t) 2 s t := by
      let T := fun z => z = j ∨ z = v ∨ z = t
      have all : ∀ i k, (i = s ∨ i = u) → T k → add D s t i k := by
        rintro _ _ (rfl|rfl) (rfl|rfl|rfl)
        · exact .inl p.2.1
        · exact .inl c
        · exact .inr ⟨rfl,rfl⟩
        · exact .inl p.2.2
        · exact .inl b
        · exact .inl p.1
      have a : s ≠ u := fun eq => n (eq.symm ▸ p.1)
      exact rectangle all (.inl rfl) (Or.inr (Or.inr rfl)) (.inl rfl) (Or.inr (Or.inr rfl))
        (two (e:=(u,j)) (f:=(u,v))
          ⟨.inr rfl,.inl rfl,a,fun eq => n (eq.symm ▸ p.2.1)⟩
          ⟨.inr rfl,.inr (.inl rfl),a,fun eq => n (eq.symm ▸ c)⟩
          (fun eq => d (congrArg Prod.snd eq).symm))
    obtain ⟨⟨i,j⟩,p⟩ : ∃ z, cross G x y z := by obtain ⟨f,q,_⟩ := w; exact ⟨_,q 0⟩
    rcases branch h w p with ⟨v,d,c,b⟩|⟨v,d,c,b⟩
    · exact make m p d c b
    · apply mirror.mp
      rw [←flipEdit]
      exact make (D:=BiLoss.flip G) (u:=j) m ⟨p.2.1,p.1,p.2.2⟩ d c b

/- An unprotected endpoint can only have one old live arm after insertion.
   Any two different incident cross columns force protection via a spare. -/
theorem weakSingle (m : ¬G x y) (s : spare G x y) (c : chain G x y)
    (weak : ¬enough G x) (p : cross G x y (i,j)) (q : cross G x y (a,k)) : j = k := by
  obtain ⟨z,n,t,d⟩ := s
  apply Classical.byContradiction
  intro ne
  have avoid (r : R) (e : G r y) (u : G r j) (v : G r k) : False :=
    weak ⟨j,p.2.1,two (e:=(z,k)) (f:=(r,k))
      ⟨n.symm,ne,q.2.1,d _ p.2.1,d _ q.2.1⟩
      ⟨fun eq => m (eq.symm ▸ e),ne,q.2.1,u,v⟩
      (fun eq => t ((show z = r from congrArg Prod.fst eq).symm ▸ e))⟩
  rcases c _ _ p q with h|h
  · exact avoid _ p.1 p.2.2 h
  · exact avoid _ q.1 h q.2.2

theorem weakArm (_m : ¬G x y) (weak : ¬enough G x) (e : G x j)
    (live : atLevel (add G x y) 2 x j) : ∃ i, cross G x y (i,j) := by
  apply Classical.byContradiction
  intro no
  refine weak ⟨j,e,mono ?_ (levelGood.2 _ _ live)⟩
  rintro ⟨i,k⟩ a
  obtain ⟨n,t,u,v,w⟩ := flySub levelGood.1 a
  have q : G i j := v.resolve_right (fun g => n g.1.symm)
  have r : G i k := w.resolve_right (fun g => n g.1.symm)
  exact ⟨n,t,u.resolve_right (fun g => no ⟨i,g.2 ▸ r,e,q⟩),q,r⟩

theorem twoArms (m : ¬G x y) (s : spare G x y) (c : chain G x y) (ne : j ≠ k)
    (u : G x j) (v : G x k) (a : atLevel (add G x y) 2 x j)
    (b : atLevel (add G x y) 2 x k) : enough G x := by
  apply Classical.byContradiction
  intro w
  obtain ⟨_,p⟩ := weakArm m w u a
  obtain ⟨_,q⟩ := weakArm m w v b
  exact ne (weakSingle m s c w p q)

end BiStream
