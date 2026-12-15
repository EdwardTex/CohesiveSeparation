import FaceLink

namespace FaceRecode
open DeltaFamily FaceCount FaceProduct FaceBranch FaceShadow FaceLink Cone
open Mass (num)
variable {V : Type} {P F : Family V} {D : List V} {E A X W : SetOf V}
  {p w d m k n : Nat}

/-- The allowed p-records have their external part in F. -/
def encode (D : List V) (p : Nat) (A : SetOf V) (F : Family V) : Family V :=
  fun X => ∀ T, num D T = p → sub T X → F (rest T A)

theorem uniformHost : uniform D p (encode D p A F) :=
  fun _ => ⟨fun f _ _ i _ l j => f _ l (comp j i),fun f T l i => f _ l i T l (reflSub _)⟩

theorem decode (g : Ground D) (her : hereditary F) (h : bounded D w F) (le : w ≤ p)
    (big : p ≤ num D X) : encode D p A F X ↔ F (rest X A) := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro b
    obtain ⟨Y,l,i,t⟩ := h _ b
    obtain ⟨T,u,v,r⟩ := fill g (r:=p) (A:=Y) (B:=X) (fun _ j => (i _ j).1)
      (by omega) big
    exact t (her _ _ (fun _ j => ⟨u _ j,(i _ j).2⟩) (f _ r v))
  exact fun f _ _ i => her _ _ (fun _ j => ⟨i _ j.1,j.2⟩) f

theorem restore (g : Ground D) (her : hereditary F) (h : bounded D w F) (le : w ≤ p)
    (a : num D A = p) (free : ∀ Y, F Y → away A Y) :
    link (encode D p A F) A = F := by
  apply antisym
  · rintro Y ⟨i,t⟩
    have r := (decode g her h le (by rw [size i,a]; omega)).mp t
    rwa [strip i] at r
  intro Y t
  have i := free Y t
  exact ⟨i,(decode g her h le (by rw [size i,a]; omega)).mpr (by rwa [strip i])⟩

theorem capped (g : Ground D) (her : hereditary F) (h : bounded D w F) (le : w ≤ p)
    (a : num D A = p) (l : limit D m F) :
    limit D (p+m) (encode D p A F) := by
  intro Y y
  by_cases z : p ≤ num D Y
  · have t := l _ ((decode g her h le z).mp y)
    have e : num D Y ≤ num D A + num D (rest Y A) := by
      apply Mass.union
      intro x _ j
      by_cases i : A x
      · exact .inl i
      exact .inr ⟨j,i⟩
    omega
  omega

/-- Every full local witness contains the new anchor. -/
theorem full (g : Ground D) (her : hereditary F) (h : bounded D w F) (le : w ≤ p)
    (a : num D A = p) (l : limit D m F)
    (f : encode D p A F W) (sizeW : num D W = p+m) : sub A W := by
  have u := cap g (capped g her h le a l) W f sizeW
  have b : encode D p A F (union A W) := by
    have z : p ≤ num D (union A W) := by
      rw [←a]
      exact Mass.mono D (fun _ _ x => Or.inl x)
    refine (decode g her h le z).mpr (her _ _ ?_ ((decode g her h le (by omega)).mp f))
    exact fun _ j => ⟨j.1.resolve_left j.2,j.2⟩
  exact fun _ i => u.2 _ b (fun _ j => .inr j) _ (.inl i)

/-- Changing record arity preserves the entire external family, the exact
    local support test at every threshold, and all maximal birth counts. -/
theorem transfer (g : Ground D) (her : hereditary P) (h : bounded D w (link P E))
    (le : w ≤ p) (a : num D A = p) (free : ∀ Y, link P E Y → away A Y)
    (l : limit D m (link P E)) :
    let Q := encode D p A (link P E)
    uniform D p Q ∧ limit D (p+m) Q ∧ link Q A = link P E ∧
    (∀ W, Q W → num D W = p+m → sub A W) ∧
    (∀ d k, feasible D E (num D E+d) (num D E+m) k P ↔ feasible D A (p+d) (p+m) k Q) ∧
    (∀ n, Many n (birth P E) ↔ Many n (birth Q A)) := by
  have eq := restore g (down her) h le a free
  refine ⟨uniformHost,capped g (down her) h le a l,eq,
    fun _ f t => full g (down her) h le a l f t,?_,?_⟩
  · intro d k
    rw [certificate,←a,certificate]
    rw [a,eq]
  intro n
  rw [FaceLink.count,FaceLink.count,eq]

/-- To lower arity to the obstruction width, reuse any subset of the old
    anchor of that size. No provision for additional vertices is needed. -/
theorem shrinkAnchor (g : Ground D) (her : hereditary P) (h : bounded D w (link P E))
    (le : w ≤ num D E) (l : limit D m (link P E)) :
    ∃ A Q, sub A E ∧ num D A = w ∧ uniform D w Q ∧ limit D (w+m) Q ∧
      link Q A = link P E ∧
      (∀ d k, feasible D E (num D E+d) (num D E+m) k P ↔ feasible D A (w+d) (w+m) k Q) ∧
      (∀ n, Many n (birth P E) ↔ Many n (birth Q A)) := by
  have z : num D (fun _ : V => False)=0 := by simp [num,MoonBound.inside]
  obtain ⟨A,_,i,a⟩ := fill g (A:=fun _ => False) (fun _ r => r.elim) (by omega) le
  obtain ⟨u,v,e,_,t,j⟩ := transfer g her h (Nat.le_refl w) a
    (fun _ f _ y r => f.1 _ y (i _ r)) l
  exact ⟨_,_,i,a,u,v,e,t,j⟩
end FaceRecode

namespace FaceRecode
open DeltaFamily FaceCount FaceProduct FaceLink
open Mass (num)
variable {V : Type} {P : Family V} {D : List V} {E : SetOf V} {w : Nat}

/-- Exact recoding to a smaller arity is possible precisely when the
    external family has that obstruction bound. -/
theorem leastArity (g : Ground D) (her : hereditary P) (hw : 1 ≤ w)
    (le : w ≤ num D E) :
    bounded D w (FaceLink.link P E) ↔
      ∃ A Q, sub A E ∧ num D A = w ∧ FaceShadow.uniform D w Q ∧
        FaceLink.link Q A = FaceLink.link P E := by
  constructor
  · intro h
    have z : num D (fun _ : V => False)=0 := by simp [num,MoonBound.inside]
    obtain ⟨A,_,i,a⟩ := fill g (A:=fun _ => False) (fun _ r => r.elim) (by omega) le
    exact ⟨A,encode D w A (FaceLink.link P E),i,a,uniformHost,
      restore g (down her) h (Nat.le_refl w) a (fun _ f _ y r => f.1 _ y (i _ r))⟩
  rintro ⟨A,Q,_,_,u,t⟩
  rw [←t]
  exact width g (FaceShadow.her u) (boundedOfUniform u) hw
end FaceRecode
