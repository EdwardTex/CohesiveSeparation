import QuotaCone

namespace QuotaBlock
open DeltaFamily FaceCount Mass PartFaces GapQuota Keyed Cone
variable {V I : Type} {P : Family V} {D : List V} {r s m : Nat} {c : V → I}
  {X : SetOf V} {asks : SetOf V → SetOf I → Prop} {t : SetOf I → Nat}

/-- Several full transversals differing only in a common set of colors.
    High requests have to see all distinguishing colors. -/
structure Bundle (P : Family V) (c : V → I) (A : SetOf I)
    (F : Fin m → SetOf V) : Prop where
  face : ∀ i, P (F i)
  fullRow : ∀ i, full c (F i)
  agree : ∀ i j v, F i v → ¬A (c v) → F j v
  apart : ∀ i j, i ≠ j → ∃ a, A a ∧ ∀ v, F i v → c v = a → ¬F j v

theorem supply {A : SetOf I} {F : Fin m → SetOf V}
    (d : Ground D) (her : hereditary P) (b : Bundle P c A F)
    (size : ∀ i, s ≤ num D (F i))
    (groups : ∀ Y, num D Y = r → ∀ J, asks Y J →
      sub J (missing c Y) ∧ ∃ L : List I, r+L.length ≤ s ∧ ∀ a, J a → a ∈ L)
    (high : ∀ J, 1 < t J → t J ≤ m ∧ sub A J)
    (row : ∃ i, sub X (F i)) (n : num D X = r) :
    live (quota P D r s c asks t) X := by
  let S := fun Y => num D Y = r ∧ ∃ i, sub Y (F i)
  refine ⟨S,?_,n,row⟩
  rintro Y ⟨l,i,y⟩
  refine ⟨⟨her _ _ y (b.face i),l⟩,fun J a => ?_⟩
  obtain ⟨miss,L,sz,all⟩ := groups Y l J a
  let R := fun W => raw P D s c Y J W ∧ ∀ Z, num D Z = r → sub Z W → S Z
  have make (j) (u : sub Y (F j)) : ∃ W, R W ∧ sub W (F j) := by
    obtain ⟨T,yt,tf,nt,g⟩ := PartGap.collect d u L (fun k _ => b.fullRow j k)
    obtain ⟨W,z,f,w⟩ := fill d tf (by omega) (size j)
    have cov : covers c W J := fun k p =>
      (g _ (all _ p)).elim fun v e => ⟨v,z _ e.1,e.2⟩
    exact ⟨W,⟨⟨comp yt z,her _ _ f (b.face j),w,cov⟩,
      fun _ k h => ⟨k,j,comp h f⟩⟩,f⟩
  suffices Many (t J) R by
    apply BlockTools.mono _ this
    rintro W ⟨⟨x,p,z,k⟩,u⟩
    exact ⟨W,⟨x,p,z,rfl,k⟩,fun _ h => u _ h.1 h.2⟩
  by_cases low : t J ≤ 1
  · obtain ⟨W,q,_⟩ := make i y
    exact BlockTools.weaken low (Part.one (v:=W) q)
  obtain ⟨le,incl⟩ := high J (by omega)
  have every (j) : sub Y (F j) :=
    fun v u => b.agree i j v (y _ u) (fun h => miss _ (incl _ h) _ u rfl)
  let pick (j) := Classical.choose (make j (every j))
  have ok (j) : R (pick j) ∧ sub (pick j) (F j) := Classical.choose_spec (make j (every j))
  apply BlockTools.weaken le
  refine ⟨pick,fun j => (ok j).1,fun j k e => ?_⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,u,z⟩ := b.apart _ _ ne
  obtain ⟨v,l,g⟩ := (ok j).1.1.2.2.2 a (incl _ u)
  exact z v ((ok j).2 _ l) g ((ok k).2 _ (e ▸ l))

/-- An active vertex needs a different row for each distinct
    completion of the same color set. -/
theorem rows {J : SetOf I} {facets : List (SetOf V)}
    (l : live (quota P D r s c asks t) X) (j : asks X J)
    (extend : ∀ W, raw P D s c X J W → ∃ F ∈ facets, sub W F)
    (proper : ∀ F ∈ facets, rainbow c F)
    (colors : ∀ W, raw P D s c X J W → ∀ z, W z → X z ∨ J (c z)) :
    Many (t J) (fun F => F ∈ facets ∧ sub X F) := by
  let R := fun W F => raw P D s c X J W ∧ F ∈ facets ∧ sub W F
  apply mapMany R _ _ (necessary l j)
  · intro W w
    obtain ⟨F,b,f⟩ := extend W w
    exact ⟨F,⟨b,comp w.1 f⟩,w,b,f⟩
  have incl (W U F) (w : R W F) (u : R U F) : sub W U := by
    intro z m
    rcases colors W w.1 z m with a|a
    · exact u.1.1 _ a
    obtain ⟨v,k,e⟩ := u.1.2.2.2 _ a
    exact proper F w.2.1 v z (u.2.2 _ k) (w.2.2 _ m) e ▸ k
  exact fun W U F w u => antisym (incl W U F w u) (incl U W F u w)

theorem collision {facets : List (SetOf V)} {x y : V}
    (proper : ∀ F ∈ facets, rainbow c F)
    (a : Many m (fun F => F ∈ facets ∧ F x))
    (b : Many m (fun F => F ∈ facets ∧ F y))
    (same : c x = c y) (small : facets.length < 2*m) : x = y := by
  classical
  apply Classical.byContradiction
  intro ne
  let p := fun F : SetOf V => decide (F x)
  have lo := BlockTools.bound (xs:=facets.filter p) a
    (fun _ h => List.mem_filter.mpr ⟨h.1,decide_eq_true h.2⟩)
  have hi := BlockTools.bound (xs:=facets.filter (fun f => !(p f))) b (by
    intro F h
    have n : ¬F x := fun z => ne (proper F h.1 x y z h.2 same)
    exact List.mem_filter.mpr ⟨h.1,by simp [p,n]⟩)
  have total : (facets.filter p).length + (facets.filter fun f => !(p f)).length =
      facets.length := by
    clear lo hi a b proper small
    induction facets with
    | nil => simp
    | cons f l ih =>
      cases e : p f <;> simp [List.filter,e] <;> omega
  omega

end QuotaBlock
