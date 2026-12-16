import BlockTools
namespace StarBarrier
open Cone
variable {V : Type} {k : Nat} {G : V → V → Prop} {a b x q : V}

def good (G : V → V → Prop) (k : Nat) (S : V → Prop) :=
  ∀ v, S v → Many k (fun w => S w ∧ G v w)

def member (G : V → V → Prop) (k : Nat) (v : V) :=
  ∃ S, good G k S ∧ S v

def add (G : V → V → Prop) (a b u v : V) :=
  G u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def big (G : V → V → Prop) (n : Nat) :=
  ∃ S, Many n S ∧ ∀ v w, S v → S w → v ≠ w → G v w

theorem skipOne {P : V → Prop} (h : Many (k+1) P) (z : V) :
    Many k (fun w => P w ∧ w ≠ z) := by
  classical
  obtain ⟨f,p,d⟩ := h
  let g := fun i : Fin k => if f i.succ = z then f 0 else f i.succ
  refine ⟨g,?_,?_⟩
  · intro i
    unfold g
    split
    · rename_i e
      exact ⟨p _,fun h => Fin.succ_ne_zero i (d _ _ (e.trans h.symm))⟩
    · exact ⟨p _,by assumption⟩
  · intro i j h
    unfold g at h
    split at h <;> split at h
    · rename_i l r
      exact Fin.succ_inj.mp (d _ _ (l.trans r.symm))
    · exact (Fin.succ_ne_zero j (d _ _ h.symm)).elim
    · exact (Fin.succ_ne_zero i (d _ _ h)).elim
    · exact Fin.succ_inj.mp (d _ _ h)

theorem union {S T : V → Prop} (s : good G k S) (t : good G k T) :
    good G k (fun v => S v ∨ T v) := by
  rintro v (h|h)
  · exact BlockTools.mono (fun w a => ⟨Or.inl a.1,a.2⟩) (s v h)
  · exact BlockTools.mono (fun w a => ⟨Or.inr a.1,a.2⟩) (t v h)

theorem internal {U : V → Prop} (u : good G k U) (ha : U a) (hb : U b) :
    member (add G a b) k q ↔ member G k q := by
  constructor
  · rintro ⟨S,g,h⟩
    refine ⟨fun v => S v ∨ U v,?_,Or.inl h⟩
    intro v m
    by_cases r : U v
    · exact BlockTools.mono (fun w e => ⟨Or.inr e.1,e.2⟩) (u v r)
    · apply BlockTools.mono _ (g v (m.resolve_right r))
      rintro w ⟨s,e|⟨rfl,_⟩|⟨rfl,_⟩⟩
      · exact ⟨Or.inl s,e⟩
      · exact (r ha).elim
      · exact (r hb).elim
  · rintro ⟨S,g,h⟩
    exact ⟨S,fun v m => BlockTools.mono (fun w e => ⟨e.1,Or.inl e.2⟩) (g v m),h⟩

-- The clique itself still has minimum degree k after removing one pair.
theorem completion (no : ¬big G (k+2)) (yes : big (add G a b) (k+2)) :
    member (add G a b) k q ↔ member G k q := by
  classical
  obtain ⟨S,n,h⟩ := yes
  have both : S a ∧ S b := by
    apply Classical.byContradiction
    intro t
    apply no
    refine ⟨S,n,?_⟩
    intro v w l r d
    rcases h v w l r d with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact (t ⟨l,r⟩).elim
    · exact (t ⟨r,l⟩).elim
  refine internal (U:=S) ?_ both.1 both.2
  intro v l
  apply BlockTools.mono _ (skipOne (skipOne n v) (if v = a then b else a))
  rintro w ⟨⟨r,d⟩,m⟩
  refine ⟨r,?_⟩
  rcases h v w l r (Ne.symm d) with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact (m (by simp)).elim
  · exact (m (by simp [d.symm])).elim

theorem cannotShare (no : ¬big G (k+2)) (yes : big (add G a b) (k+2))
    (off : ¬member G k q) (on : member (add G a b) k q) : False :=
  off ((completion no yes).mp on)

-- If the two leaves are already supported, either can supply the center.
theorem exchange {U : V → Prop} (u : good G k U) (ha : U a) (hb : U b)
    (gap : ¬G x b) (h : member (add G x a) k q) : member (add G x b) k q := by
  classical
  obtain ⟨S,s,m⟩ := h
  refine ⟨fun v => S v ∨ U v,?_,Or.inl m⟩
  intro v l
  by_cases r : U v
  · exact BlockTools.mono (fun w e => ⟨Or.inr e.1,Or.inl e.2⟩) (u v r)
  by_cases t : v = x
  · subst v
    apply mapMany (fun i j => (G x i ∧ j = i) ∨ (i = a ∧ j = b)) _ _
      (s x (l.resolve_right r))
    · rintro w ⟨z,e|⟨_,e⟩|⟨e,_⟩⟩
      · exact ⟨w,⟨Or.inl z,Or.inl e⟩,Or.inl ⟨e,rfl⟩⟩
      · exact ⟨b,⟨Or.inr hb,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,Or.inr ⟨e,rfl⟩⟩
      · exact (r (e.symm ▸ ha)).elim
    · rintro i j w (⟨g,l⟩|⟨g,l⟩) (⟨f,y⟩|⟨f,y⟩)
      · exact l.symm.trans y
      · exact (gap ((l.symm.trans y) ▸ g)).elim
      · exact (gap ((y.symm.trans l) ▸ f)).elim
      · exact g.trans f.symm
  · apply BlockTools.mono _ (s v (l.resolve_right r))
    rintro w ⟨z,e|⟨e,_⟩|⟨e,_⟩⟩
    · exact ⟨Or.inl z,Or.inl e⟩
    · exact (t e).elim
    · exact (r (e.symm ▸ ha)).elim

theorem swap (left : member G k a) (right : member G k b)
    (ga : ¬G x a) (gb : ¬G x b) :
    member (add G x a) k q ↔ member (add G x b) k q := by
  obtain ⟨S,s,l⟩ := left
  obtain ⟨T,t,r⟩ := right
  exact ⟨exchange (union s t) (.inl l) (.inr r) gb,
         exchange (union s t) (.inr r) (.inl l) ga⟩

-- All edges outside the star already belong to G.
theorem permanent {H : V → V → Prop} {S : V → Prop}
    (star : ∀ v w, v ≠ x → w ≠ x → H v w → G v w)
    (n : Many (k+2) S) (h : ∀ v w, S v → S w → v ≠ w → H v w)
    (l : S a) (ne : a ≠ x) : member G k a := by
  refine ⟨fun v => S v ∧ v ≠ x,?_,l,ne⟩
  rintro v ⟨m,d⟩
  apply BlockTools.mono _ (skipOne (skipOne n x) v)
  exact fun w t => ⟨t.1,star v w d t.1.2 (h v w m t.1.1 (Ne.symm t.2))⟩

theorem saturate {U : V → Prop} (u : good G k U)
    (ports : Many k (fun w => U w ∧ G x w)) : member G k x := by
  refine ⟨fun v => v = x ∨ U v,?_,Or.inl rfl⟩
  rintro v (rfl|r)
  · exact BlockTools.mono (fun w t => ⟨Or.inr t.1,t.2⟩) ports
  · exact BlockTools.mono (fun w t => ⟨Or.inr t.1,t.2⟩) (u v r)

end StarBarrier
