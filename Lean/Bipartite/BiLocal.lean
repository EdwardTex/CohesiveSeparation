import BiLevel

namespace BiStream
open BiBoundary BiLoss Cone BlockTools ButterflyBlock
variable {R C : Type} {G : Mat R C} {x a i : R} {y b j : C}

theorem liftOld (u : atLevel G 2 i j) : atLevel (add G x y) 2 i j := by
  obtain ⟨D,h,d⟩ := u
  exact ⟨D,⟨fun _ _ e => .inl (h.1 _ _ e),h.2⟩,d⟩

/- Remove both edited arms from the new solution and restore the old
   solution. Every remaining cell still has its two witnesses. -/
theorem outside (m : ¬G x y) (l : spare G x y) (r : spare (BiLoss.flip G) y x)
    (c : chain G x y) (na : a ≠ x) (nb : b ≠ y)
    (u : atLevel (add G x y) 2 a b) : atLevel G 2 a b := by
  let H := add G x y
  let X : Mat R C := fun i j =>
    atLevel G 2 i j ∨ (i ≠ x ∧ j ≠ y ∧ atLevel H 2 i j)
  have old (i : R) (j : C) (e : atLevel H 2 i j) (z : i ≠ x ∨ j ≠ y) : G i j :=
    (levelGood.1 _ _ e).resolve_right (fun g => z.elim (· g.1) (· g.2))
  have keep : ∀ i j, X i j → Many 2 (fly X i j) := by
    rintro i j live
    by_cases past : atLevel G 2 i j
    · exact mono (fun _ f => flySub (H:=X) (fun _ _ p => .inl p) f) (levelGood.2 _ _ past)
    obtain ⟨v,w,e⟩ := live.resolve_left past
    apply mono _ (levelGood.2 _ _ e)
    rintro ⟨s,t⟩ ⟨ns,nt,p,q,z⟩
    change i ≠ s at ns
    change j ≠ t at nt
    change atLevel H 2 i t at p
    change atLevel H 2 s j at q
    change atLevel H 2 s t at z
    have fp := old _ _ p (.inl v)
    have fq := old _ _ q (.inr w)
    refine ⟨ns,nt,?_⟩
    by_cases ds : s = x
    · subst s
      by_cases dt : t = y
      · subst t
        exact (past (insideLevel m l r c ((newCell m c).mp z)
          (i:=i) (j:=j) ⟨fp,fq,old _ _ e (.inl v)⟩).1).elim
      · have fz := old _ _ z (.inr dt)
        have k := twoArms m l c nt fq fz q z
        exact ⟨.inr ⟨v,dt,p⟩,.inl (wide l k fq),.inl (wide l k fz)⟩
    · by_cases dt : t = y
      · subst t
        have fz := old _ _ z (.inl ds)
        have k : enough (BiLoss.flip G) y := by
          apply twoArms (G:=BiLoss.flip G) m r (flipChain c) ns fp fz
          · rw [flipEdit]; exact mirror.mpr p
          · rw [flipEdit]; exact mirror.mpr z
        exact ⟨.inl (mirror.mp (wide r k fp)),.inr ⟨ds,w,q⟩,.inl (mirror.mp (wide r k fz))⟩
      · exact ⟨.inr ⟨v,dt,p⟩,.inr ⟨ds,w,q⟩,.inr ⟨ds,dt,z⟩⟩
  exact ⟨X,⟨fun _ _ p => p.elim (levelGood.1 _ _) (fun q =>
    old _ _ q.2.2 (.inl q.1)),keep⟩,.inr ⟨na,nb,u⟩⟩

def changedAt (G : Mat R C) (x : R) (y : C) (i : R) (j : C) :=
  G i j ∧ atLevel (add G x y) 2 i j ∧ ¬atLevel G 2 i j

def weakHit (G : Mat R C) (x : R) (y j : C) :=
  ¬enough G x ∧ ∃ i, cross G x y (i,j)

theorem locate (m : ¬G x y) (l : spare G x y) (r : spare (BiLoss.flip G) y x)
    (c : chain G x y) :
    changedAt G x y a b ↔ Many 2 (cross G x y) ∧
      ((a = x ∧ weakHit G x y b) ∨ (b = y ∧ weakHit (BiLoss.flip G) y x a)) := by
  constructor
  · rintro ⟨p,u,n⟩
    refine ⟨(decision m c ((backups m).mpr ⟨l,r⟩)).mp ⟨a,b,p,u,n⟩ |>.1,?_⟩
    by_cases e : a = x
    · subst a
      have z : ¬enough G x := fun h => n (wide l h p)
      exact .inl ⟨rfl,z,weakArm m z p u⟩
    by_cases t : b = y
    · subst b
      have z : ¬enough (BiLoss.flip G) y := fun h => n (mirror.mp (wide r h p))
      refine .inr ⟨rfl,z,weakArm (G:=BiLoss.flip G) m z p ?_⟩
      rw [flipEdit]; exact mirror.mpr u
    exact (n (outside m l r c e t u)).elim
  · rintro ⟨w,(⟨rfl,z,i,p⟩|⟨rfl,z,j,p⟩)⟩
    · exact ⟨p.2.1,(insideLevel m l r c w p).2.1,fun e => z (rowTest e)⟩
    · have q : cross G x b (a,j) := ⟨p.2.1,p.1,p.2.2⟩
      exact ⟨q.1,(insideLevel m l r c w q).2.2,fun e => z (rowTest (mirror.mpr e))⟩

theorem oneOld (m : ¬G x y) (h : few (add G x y) x y) (t : intact G x y)
    (p : changedAt G x y i j) (q : changedAt G x y a b) : i = a ∧ j = b := by
  obtain ⟨l,r⟩ := (backups m).mp t
  have c := nested h
  have u := (locate m l r c).mp p
  have v := (locate m l r c).mp q
  have e := u.1
  have notBoth (ix : ¬enough G x) (iy : ¬enough (BiLoss.flip G) y) : False := by
    obtain ⟨f,g,d⟩ := e
    have p := g 0
    have q := g 1
    have fst := weakSingle (G:=BiLoss.flip G) (i:=(f 0).2) (a:=(f 1).2)
      (j:=(f 0).1) (k:=(f 1).1) m r (flipChain c) iy
      ⟨p.2.1,p.1,p.2.2⟩ ⟨q.2.1,q.1,q.2.2⟩
    have snd := weakSingle m l c ix (i:=(f 0).1) (j:=(f 0).2) (a:=(f 1).1) (k:=(f 1).2) p q
    exact (by decide : (0:Fin 2) ≠ 1) (d 0 1 (Prod.ext fst snd))
  rcases u.2 with ⟨e,w,_,f⟩|⟨e,w,_,f⟩ <;>
    rcases v.2 with ⟨g,z,_,b⟩|⟨g,z,_,b⟩
  · exact ⟨e.trans g.symm,weakSingle m l c w f b⟩
  · exact (notBoth w z).elim
  · exact (notBoth z w).elim
  · exact ⟨weakSingle (G:=BiLoss.flip G) m r (flipChain c) w f b,e.trans g.symm⟩

end BiStream
