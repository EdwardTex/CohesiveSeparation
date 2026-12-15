import TwoBirthHost

namespace TwoBirthHost
open SilentCore Online
variable {V : Type} {G F H : Dig V} {U : V → Prop} {a b : V}

def Complete (G : Dig V) (U : V → Prop) :=
  ∀ x, U x → ∀ y, U y → x ≠ y → G x y
def Maximal (G : Dig V) (U : V → Prop) :=
  Complete G U ∧ ∀ z, (∀ y, U y → z ≠ y → G z y) → U z

theorem additional (add : Adds G F a b) (ne : a ≠ b) (m : Maximal F U) :
    ¬Maximal G U ↔ U a ∧ U b := by
  constructor
  · intro n
    apply Classical.byContradiction
    intro t
    apply n
    constructor
    · intro x u y v d
      rcases (add.2 x y).mp (m.1 x u y v d) with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (t ⟨u,v⟩).elim
      · exact (t ⟨v,u⟩).elim
    · exact fun z p => m.2 z fun y u d => (add.2 z y).mpr (.inl (p y u d))
  · exact fun h c => add.1 (c.1 a h.1 b h.2 ne)

theorem lostWitness (add : Adds G F a b) (m : Maximal G U) (n : ¬Maximal F U) :
    ∃ z, ¬U z ∧ (z = a ∨ z = b) ∧ (∀ y, U y → F z y) := by
  have c : Complete F U := fun x p y q d => (add.2 x y).mpr (.inl (m.1 x p y q d))
  have w : ∃ z, ¬U z ∧ ∀ y, U y → F z y := by
    apply Classical.byContradiction
    intro t
    apply n
    exact ⟨c,fun z p => Classical.byContradiction fun d =>
      t ⟨z,d,fun y u => p y u (fun e => d (e.symm ▸ u))⟩⟩
  obtain ⟨z,h,p⟩ := w
  refine ⟨z,h,?_,p⟩
  apply Classical.byContradiction
  intro t
  exact h (m.2 z fun y u _ => ((add.2 z y).mp (p y u)).resolve_right
    (fun r => t (r.imp And.left And.left)))

variable {e : Key H}
abbrev l (e : Key H) := port H e.val.1
abbrev r (e : Key H) := port H e.val.2
def outerFace (e : Key H) (z : Node H) := z = l e ∨ z = r e ∨ z = hub H
def innerFace (e : Key H) (z : Node H) := z = l e ∨ z = r e ∨ ∃ i, z = inner e i

theorem edit (add : Adds G F e.val.1 e.val.2) :
    Adds (host H G) (host H F) (l e) (r e) := by
  refine ⟨add.1,?_⟩
  rintro ((_ | x)|⟨f,i⟩) ((_ | y)|⟨g,j⟩) <;>
    simp [host,net,l,r,port,TriangleCap.star,add.2]

theorem common (o : ButterflyCone.Oriented H) (free : TriangleCap.Free F)
    (p : F e.val.1 e.val.2) (z : Node H)
    (u : host H F (l e) z) (v : host H F (r e) z) :
    z = hub H ∨ ∃ i, z = inner e i := by
  have ne := ButterflyCap.distinct o e
  rcases z with (_|x)|⟨f,i|b⟩
  · exact .inl rfl
  · exact (free _ _ _ p u v).elim
  · change e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 at u
    change e.val.2 = f.val.1 ∨ e.val.2 = f.val.2 at v
    have neq := ButterflyCap.distinct o f
    have a := e.property
    have b := f.property
    have no := o _ _ a
    have eq : e.val = f.val := by
      apply Prod.ext <;> grind
    cases Subtype.ext eq
    exact .inr ⟨i,rfl⟩
  · exact (ne (Eq.trans (show e.val.1 = tip f b from u)
      (show e.val.2 = tip f b from v).symm)).elim

theorem innerComplete (s : TriangleBlock.Sym F) (p : F e.val.1 e.val.2) :
    Complete (host H F) (innerFace e) := by
  rintro x (rfl|rfl|⟨i,rfl⟩) y (rfl|rfl|⟨j,rfl⟩) d <;>
    simp_all [inner,l,r,port,host,net,linked,attached,TriangleCap.star]
  exact s _ _ p

theorem outerComplete (s : TriangleBlock.Sym F) (p : F e.val.1 e.val.2) :
    Complete (host H F) (outerFace e) := by
  rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) d <;>
    simp_all [hub,l,r,port,host,net,TriangleCap.star]
  exact s _ _ p

theorem faces (o : ButterflyCone.Oriented H) (s : TriangleBlock.Sym F)
    (free : TriangleCap.Free F) (p : F e.val.1 e.val.2) :
    Maximal (host H F) (outerFace e) ∧ Maximal (host H F) (innerFace e) := by
  have z : ∀ U : Node H → Prop, U (l e) → U (r e) → ∀ x, (∀ y, U y → x ≠ y → host H F x y) →
      x = l e ∨ x = r e ∨ x = hub H ∨ ∃ i, x = inner e i := by
    intro U a b x h
    by_cases t : x = l e
    · exact .inl t
    by_cases w : x = r e
    · exact .inr (.inl w)
    exact .inr (.inr (common o free p x (symmetry s _ _ (h _ a t)) (symmetry s _ _ (h _ b w))))
  constructor
  · refine ⟨outerComplete s p,fun x h => ?_⟩
    rcases z _ (.inl rfl) (.inr (.inl rfl)) x h with t|t|t|⟨i,rfl⟩
    · exact .inl t
    · exact .inr (.inl t)
    · exact .inr (.inr t)
    · exact False.elim (h (hub H) (.inr (.inr rfl)) (by simp [inner,hub]))
  · refine ⟨innerComplete s p,fun x h => ?_⟩
    rcases z _ (.inl rfl) (.inr (.inl rfl)) x h with t|t|rfl|t
    · exact .inl t
    · exact .inr (.inl t)
    · exact False.elim (h (inner e 0) (.inr (.inr ⟨0,rfl⟩)) (by simp [inner,hub]))
    · exact .inr (.inr t)

theorem contained (o : ButterflyCone.Oriented H) (_s : TriangleBlock.Sym F)
    (free : TriangleCap.Free F) (p : F e.val.1 e.val.2) {Q : Node H → Prop}
    (m : Complete (host H F) Q) (a : Q (l e)) (b : Q (r e)) :
    (∀ z, Q z → outerFace e z) ∨ ∀ z, Q z → innerFace e z := by
  have cover : ∀ z, Q z → z ≠ l e → z ≠ r e → z = hub H ∨ ∃ i, z = inner e i :=
    fun z q h g => common o free p z (m _ a _ q (Ne.symm h)) (m _ b _ q (Ne.symm g))
  by_cases u : Q (hub H)
  · left
    intro z q
    by_cases h : z = l e
    · exact .inl h
    by_cases g : z = r e
    · exact .inr (.inl g)
    rcases cover z q h g with f|⟨i,rfl⟩
    · exact .inr (.inr f)
    exact False.elim (m _ u _ q (by simp [hub,inner]))
  · right
    intro z q
    by_cases h : z = l e
    · exact .inl h
    by_cases g : z = r e
    · exact .inr (.inl g)
    exact .inr (.inr ((cover z q h g).resolve_left (fun t => u (t ▸ q))))

theorem noLoss (o : ButterflyCone.Oriented H) (s : TriangleBlock.Sym F)
    (free : TriangleCap.Free F)
    (min : ∀ x, ∃ w, G w x)
    (add : Adds G F e.val.1 e.val.2)
    (Q : Node H → Prop) (m : Maximal (host H G) Q) : Maximal (host H F) Q := by
  have a := edit (e:=e) add
  have p := (add.2 _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  apply Classical.byContradiction
  intro n
  obtain ⟨z,out,which,all⟩ := lostWitness a m n
  obtain ⟨w,q,d⟩ : ∃ w, Q w ∧ ¬host H G z w := by
    apply Classical.byContradiction
    intro no
    exact out (m.2 _ fun w x _ => Classical.byContradiction (fun f => no ⟨w,x,f⟩))
  have ends := ((a.2 _ _).mp (all w q)).resolve_left d
  let T := fun x => Q x ∨ x = z
  have ok : Complete (host H F) T := by
    rintro x (u|rfl) y (v|rfl) ne
    · exact (a.2 _ _).mpr (.inl (m.1 x u y v ne))
    · exact symmetry s _ _ (all _ u)
    · exact all _ v
    · exact (ne rfl).elim
  have both : T (l e) ∧ T (r e) := by unfold T; grind
  have sub := contained o s free p ok both.1 both.2
  rcases sub with u|u
  · rcases which with rfl|rfl
    · obtain ⟨j,t⟩ := min e.val.2
      have c : Q (port H j) := by
        apply m.2
        intro y g _
        rcases u y (.inl g) with rfl|rfl|rfl
        · exact (out g).elim
        · exact t
        · trivial
      exact free _ _ _ p (all _ c) (s _ _ ((add.2 _ _).mpr (.inl t)))
    · obtain ⟨j,t⟩ := min e.val.1
      have c : Q (port H j) := by
        apply m.2
        intro y g _
        rcases u y (.inl g) with rfl|rfl|rfl
        · exact t
        · exact (out g).elim
        · trivial
      exact free _ _ _ p (s _ _ ((add.2 _ _).mpr (.inl t))) (all _ c)
  · rcases which with rfl|rfl
    · have c : Q (guard e true) := by
        apply m.2
        intro y g _
        rcases u y (.inl g) with rfl|rfl|⟨i,rfl⟩
        · exact (out g).elim
        · rfl
        · exact ⟨rfl,trivial⟩
      exact ButterflyCap.distinct o e (all _ c)
    · have c : Q (guard e false) := by
        apply m.2
        intro y g _
        rcases u y (.inl g) with rfl|rfl|⟨i,rfl⟩
        · rfl
        · exact (out g).elim
        · exact ⟨rfl,trivial⟩
      exact ButterflyCap.distinct o e (Eq.symm (all _ c))

theorem delta (o : ButterflyCone.Oriented H) (s : TriangleBlock.Sym F)
    (free : TriangleCap.Free F) (add : Adds G F e.val.1 e.val.2) :
    outerFace e ≠ innerFace e ∧
    ∀ Q, (Maximal (host H F) Q ∧ ¬Maximal (host H G) Q) ↔
      Q = outerFace e ∨ Q = innerFace e := by
  have p := (add.2 _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have ne : l e ≠ r e := by simp [l,r,port,ButterflyCap.distinct o e]
  have a := edit (e:=e) add
  have ⟨u,v⟩ := faces o s free p
  constructor
  · intro eq
    have t : outerFace e (hub H) := .inr (.inr rfl)
    rw [eq] at t
    simp [innerFace,hub,l,r,port,inner] at t
  intro Q
  constructor
  · rintro ⟨m,n⟩
    have b := (additional a ne m).mp n
    have eq : ∀ R, Complete (host H F) R → (∀ z, Q z → R z) → Q = R := by
      intro R c sub
      funext x
      exact propext ⟨sub x,fun g => m.2 _ (fun y h d => c _ g _ (sub y h) d)⟩
    exact (contained o s free p m.1 b.1 b.2).imp (eq _ u.1) (eq _ v.1)
  · rintro (rfl|rfl)
    · exact ⟨u,(additional a ne u).mpr ⟨.inl rfl,.inr (.inl rfl)⟩⟩
    · exact ⟨v,(additional a ne v).mpr ⟨.inl rfl,.inr (.inl rfl)⟩⟩
end TwoBirthHost
