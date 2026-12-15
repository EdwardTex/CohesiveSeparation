import FaceWidth

namespace FaceWidthPort
open DeltaFamily FaceAnchor FaceBranch FaceProduct FaceCount FaceLink FaceWidth Cone
open Mass (num)
variable {V : Type} {C P : Family V} {D : List V} {E A : SetOf V} {x : V}
  {w i r s k : Nat}

theorem pinWidth (her : hereditary P) (h : bounded D w P) : bounded D w (cut P A) := by
  intro X t
  obtain ⟨Y,l,j,b⟩ := h (union A X) t
  refine ⟨rest Y A,Nat.le_trans (Mass.mono D (fun _ _ v => v.1)) l,
    fun _ v => (j _ v.1).resolve_left v.2,?_⟩
  intro a
  refine b (her _ _ ?_ a)
  intro y v
  by_cases f : A y
  · exact .inl f
  exact .inr ⟨v,f⟩

theorem pinCap (her : hereditary P) (cap : top P D s) : top (cut P A) D s := by
  intro W t n
  have a := cap W (her _ _ (fun _ j => .inr j) t) n
  exact (maximalIff her).mpr ⟨a,fun _ j => a.2 _ t (fun _ i => .inr i) _ (.inl j)⟩

/-- At the numerical bound, a feasible additional pin cannot lose a birth. -/
theorem retain (g : Ground D) (her : hereditary P) (hw : 3 ≤ w)
    (h : bounded D w P) (cap : top P D s)
    (a : num D E ≤ r) (rs : r ≤ s) (hk : 3 ≤ k)
    (few : ¬Many (FaceRate.bound (w-1) (s-r) (r-num D E+2)+1) (birth P E))
    (v : V) (f : FaceShadow.feasible D E r s k (cut P (put E v))) :
    ∀ W, birth P E W → birth (cut P (put E v)) E W := by
  intro W b
  apply Classical.byContradiction
  intro no
  have z := FaceThree.localBound g hw (restrict her) (pinWidth her h)
    (pinCap her cap) a rs hk f
  apply few
  apply BlockTools.mono _ (BlockTools.addOne W z no)
  rintro Y (rfl|t)
  · exact b
  exact ((FaceAnchor.births her (fun _ j => .inl j)).mp t).1

/-- Every nonempty certificate at the bound admits an old r-face
    with between one and k-1 distinct local witnesses. -/
theorem port (g : Ground D) (her : hereditary P) (hw : 3 ≤ w)
    (h : bounded D w (FaceLink.link P E)) (l : limit D (s-num D E) (FaceLink.link P E))
    (a : num D E ≤ r) (rs : r ≤ s) (hk : 3 ≤ k)
    (few : ¬Many (FaceRate.bound (w-1) (s-r) (r-num D E+2)+1) (birth P E))
    (ne : ∃ W, C W) (ok : ∀ W, C W → sub E W ∧ P W ∧ num D W = s)
    (rel : relative D E r k C) (u : E x) :
    ∃ T, num D T = r ∧ ¬sub E T ∧ sub (drop E x) T ∧ (∃ W, C W ∧ sub T W) ∧
      ¬Many k (fun W => C W ∧ sub T W) := by
  have full (W) (w : C W) : sub E W ∧ cut P E W ∧ num D W = s :=
    ⟨(ok _ w).1,(reduce her (ok _ w).1).mpr (ok _ w).2.1,(ok _ w).2.2⟩
  have cap := localCap g (by omega) l
  have site := FaceThree.fromRows g hw (restrict her) (localWidth h) cap a rs hk ne full rel
  obtain ⟨W,T,b,c,j⟩ := HubTruss.pair (BlockTools.weaken (by omega) (FaceRows.easy site))
  obtain ⟨v,t,f⟩ := FaceRows.differ site b c j
  have z := retain g (restrict her) hw (localWidth h) cap a rs hk
    (E:=E) (fun m => few (BlockTools.mono
       (fun _ y => ((FaceAnchor.births her (reflSub E)).mp y).1) m))
  exact FaceAnchor.interface (restrict her) z cap g u full rel ⟨_,b,t⟩ ⟨_,c,f⟩

/-- A higher object rank at the same witness rank cannot even pass the
    local support test at this budget. Only the edited link is restricted. -/
theorem higher (g : Ground D) (her : hereditary P) (hw : 3 ≤ w)
    (h : bounded D w (FaceLink.link P E)) (l : limit D (s-num D E) (FaceLink.link P E))
    (a : num D E ≤ r) (ri : r < i) (is' : i ≤ s) (hk : 3 ≤ k) (u : E x)
    (f : FaceShadow.feasible D E i s k P) :
    Many (FaceRate.bound (w-1) (s-r) (r-num D E+2)+1) (birth P E) := by
  apply Classical.byContradiction
  intro few
  obtain ⟨H,ne,ok,rel⟩ := f
  have enough (W) (b : H W) (X) (e : sub E X) (j : sub X W) (z : num D X ≤ i) :
      Many k (fun T => H T ∧ sub X T) := by
    obtain ⟨Z,y,t,n⟩ := fill g j z ((ok W b).2.2.symm ▸ is')
    exact BlockTools.mono (fun _ v => ⟨v.1,comp y v.2⟩) (rel W b Z (comp e y) t n)
  have base : relative D E r k H := fun W b X e j z => enough W b X e j (by omega)
  obtain ⟨T,n,_,j,⟨W,b,t⟩,no⟩ := port g her hw h l a (by omega) hk few ne ok base u
  have y : sub E (put T x) := by
    intro v e
    by_cases m : v=x
    · exact .inr m
    exact .inl (j _ ⟨e,m⟩)
  have z : sub (put T x) W := fun _ v => v.elim (t _) (fun m => m.symm ▸ (ok _ b).1 _ u)
  have many := enough W b _ y z (by have := FaceDyadic.insertBound g T x; omega)
  exact no (BlockTools.mono (fun _ v => ⟨v.1,fun _ j => v.2 _ (.inl j)⟩) many)
end FaceWidthPort
