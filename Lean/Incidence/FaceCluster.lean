import FaceRows
import FaceColumns

namespace FaceCluster
open DeltaFamily FaceCount FaceProduct FaceBranch FaceDeficit FaceRows Cone
open FaceColumns (col rev)
open FaceCube (used tops join)
open Mass (num)
variable {V : Type} {C P : Family V} {D : List V} {Z Y U W T X : SetOf V}
  {p d q : Nat} {x y : V}

def dense (D : List V) (p : Nat) (C : Family V) :=
  ∀ Z, sub Z (used C) → num D Z < p → occurs C Z

/-- A small missing set already pays for the full product. -/
theorem density (s : Site D p d q C P X) (depth : p-1 ≤ d)
    (few : ¬Many (rate (p-1) (d+2)) C) : dense D p C := by
  intro Y u h
  apply Classical.byContradiction
  intro b
  obtain ⟨Z,i,t⟩ := FaceCritical.minimalIn s.g b
  have a := lowerTwo s.g s.ne (comp i u) t.1
  have y := Mass.mono D (fun x _ => i x)
  let c := num D Z - 1
  have ce : num D Z = c+1 := by dsimp [c]; omega
  have count (x) (j : Z x) := FaceRows.rows (pin s t j ce (by omega))
  have v := FaceRate.liftSmall (q:=q) (n:=d-c+2) (b:=p-1) (c:=c)
    (by have := s.hp; omega) (by omega) (by omega)
  rw [show d-c+2+c=d+2 by omega,←ce] at v
  exact few (BlockTools.weaken v (total s.g t.1 (FaceRate.positive (by omega)) count))

structure Edge (D : List V) (p : Nat) (C : Family V) (Z : SetOf V) : Prop where
  use : sub Z (used C)
  size : num D Z = p
  miss : ¬occurs C Z

theorem exactSize (a : dense D p C) (u : sub Z (used C)) (l : num D Z ≤ p)
    (b : ¬occurs C Z) : Edge D p C Z :=
  ⟨u,Nat.le_antisymm l (Nat.le_of_not_gt fun f => b (a _ u f)),b⟩

theorem drops (g : Ground D) (a : dense D p C) (e : Edge D p C Z) :
    minimal C Z := by
  refine ⟨e.miss,fun x i => a _ (fun _ t => e.use _ t.1) ?_⟩
  have := minus g i
  rw [←e.size]
  omega

structure Base (D : List V) (p q : Nat) (C P : Family V) (X : SetOf V) : Prop where
  site : Site D p (2*p-3) q C P X
  rich : dense D p C
  few : ¬Many (p*(2*p)) C

theorem child (b : Base D p q C P X) (e : Edge D p C Z) (i : Z x) :
    Site D p (p-2) q (single C Z x) P (union X (drop Z x)) := by
  have h := b.site.hp
  have a := pin b.site (drops b.site.g b.rich e) i
    (show num D Z = p-1+1 by rw [e.size]; omega) (by omega)
  rwa [show 2*p-3-(p-1) = p-2 by omega] at a

theorem branch (b : Base D p q C P X) (e : Edge D p C Z) (i : Z x) :
    Many (2*p-1) (single C Z x) := by
  have h := b.site.hp
  have t := FaceRows.critical (child b e i) (by omega)
  rw [show p-2+2=(p-1)+1 by omega,FaceRate.critical (by omega)] at t
  split at t <;> exact BlockTools.weaken (by omega) t

/-- If x is absent, some full conflict through x is blocked by this row. -/
theorem blocker (b : Base D p q C P X) (w : C W) (u : used C x) (n : ¬W x) :
    ∃ Z, Edge D p C Z ∧ Z x ∧ sub (drop Z x) W := by
  obtain ⟨Z,v,f,l,j,t⟩ := obstruct b.site w u n
  exact ⟨Z,exactSize b.rich v l (missing b.site f),j,t⟩

theorem distance (b : Base D p q C P X) (w : C W) (i : W x) (u : used C y) (j : ¬W y) :
    Many p (fun T => C T ∧ T x ∧ ¬T y) := by
  obtain ⟨Z,e,t,l⟩ := blocker b w u j
  have h := b.site.hp
  let A := put (drop Z y) x
  have m : num D A ≤ p := by
    have := minus b.site.g t
    have := e.size
    have := FaceDyadic.insertBound b.site.g (drop Z y) x
    dsimp [A]; omega
  have a := greedy b.site.g (anti b.site) b.site.sup (X:=A) (n:=p-3)
    ⟨_,w,fun _ r => r.elim (l _) (fun j => j.symm ▸ i)⟩ (by omega)
  exact BlockTools.mono (fun _ r => ⟨r.1,r.2 _ (.inr rfl),
    avoid e.miss ⟨r.1,fun _ g => r.2 _ (.inl g)⟩⟩) (BlockTools.weaken (by omega) a)

/-- A used vertex absent throughout a branch has the omitted column. -/
theorem forced (b : Base D p q C P X) (e : Edge D p C Z) (i : Z x) (u : used C y)
    (n : ¬used (single C Z x) y) : col C x y := by
  have h := b.site.hp
  have count := sum b.site.g e.miss (by omega : 0 < 2*p-1) (fun _ j => branch b e j)
  rw [e.size] at count
  have eq : p*(2*p-1)+p=p*(2*p) := by rw [←Nat.mul_succ,show (2*p-1).succ=2*p by omega]
  have forward (W) (w : C W) (a : W y) : W x := by
    apply Classical.byContradiction
    intro k
    have m := distance b w a (e.use _ i) k
    apply b.few
    rw [←eq]
    refine join count m ?_ (fun _ z => z.elim fun _ f => f.2.1) (fun _ z => z.1)
    rintro T ⟨j,_,v⟩ ⟨_,l,r⟩
    by_cases g : x=j
    · exact n ⟨_,g.symm ▸ v,l⟩
    exact r (v.2 _ ⟨i,g⟩)
  have outside : ¬drop Z x y := by
    obtain ⟨W,w,l⟩ := (drops b.site.g b.rich e).2 _ i
    exact fun t => n ⟨_,⟨w,l⟩,l _ t⟩
  let Y := put (drop Z x) y
  have f : Edge D p C Y := by
    refine ⟨fun _ t => t.elim (fun a => e.use _ a.1) (fun r => r.symm ▸ u),?_,?_⟩
    · rw [show Y=put (drop Z x) y from rfl,plus b.site.g _ outside,minus b.site.g i,e.size]
    exact fun ⟨_,w,l⟩ => n ⟨_,⟨w,fun _ t => l _ (.inl t)⟩,l _ (.inr rfl)⟩
  have count' := sum b.site.g f.miss (by omega : 0 < 2*p-1) (fun _ j => branch b f j)
  rw [f.size] at count'
  refine fun W w => ⟨?_,forward W w⟩
  intro a
  apply Classical.byContradiction
  intro k
  apply b.few
  rw [←eq]
  refine join count' (distance b w a u k) ?_
    (fun _ z => z.elim fun _ g => g.2.1) (fun _ z => z.1)
  rintro T ⟨j,_,v⟩ ⟨_,l,r⟩
  by_cases g : y=j
  · subst j
    exact avoid e.miss ⟨v.1,fun _ t => v.2 _ ⟨.inl t,fun a => outside (a ▸ t)⟩⟩ l
  exact r (v.2 _ ⟨.inr rfl,g⟩)

def touches (C : Family V) (Z Y : SetOf V) :=
  ∃ x y, Z x ∧ Y y ∧ col C x y

def zone (D : List V) (p : Nat) (C : Family V) (Z : SetOf V) :=
  fun x => ∃ Y, Edge D p C Y ∧ touches C Z Y ∧ Y x

def central (D : List V) (p : Nat) (C : Family V) (Z : SetOf V) (x : V) :=
  ∀ Y, Edge D p C Y → touches C Z Y → ∃ y, Y y ∧ col C x y

theorem symm (t : touches C Z Y) : touches C Y Z := by
  obtain ⟨x,y,i,j,g⟩ := t
  exact ⟨_,_,j,i,rev g⟩

theorem into (e : Edge D p C Z) : sub Z (zone D p C Z) :=
  fun x i => ⟨Z,e,⟨x,x,i,i,fun _ _ => Iff.rfl⟩,i⟩

theorem thin (b : Base D p q C P X) (e : Edge D p C Z) :
    ∃ x, Z x ∧ ¬Many (2*p) (single C Z x) := by
  apply Classical.byContradiction
  intro a
  apply b.few
  have t := total b.site.g e.miss (by have := b.site.hp; omega : 0 < 2*p)
    (fun x j => Classical.byContradiction fun f => a ⟨x,j,f⟩)
  rwa [e.size] at t

theorem localDense (b : Base D p q C P X) (e : Edge D p C Z) (i : Z x)
    (l : ¬Many (2*p) (single C Z x)) : dense D p (single C Z x) := by
  intro Y u a
  apply Classical.byContradiction
  intro n
  have s := child b e i
  obtain ⟨T,j,t⟩ := FaceCritical.minimalIn s.g n
  have v := Mass.mono D (fun z _ => j z)
  have h := s.hp
  have z := manySmall s.g (anti s) s.sup t (lowerTwo s.g s.ne (comp j u) t.1) (by omega)
  exact l (BlockTools.weaken (by omega) z)

theorem center (b : Base D p q C P X) (e : Edge D p C Z) :
    ∃ x, Z x ∧ central D p C Z x := by
  obtain ⟨x,i,l⟩ := thin b e
  refine ⟨x,i,?_⟩
  rintro Y f ⟨a,y,j,k,h⟩
  apply Classical.byContradiction
  intro no
  have u (z) (v : Y z) : used (single C Z x) z :=
    Classical.byContradiction fun n => no ⟨z,v,forced b e i (f.use _ v) n⟩
  have ne : a ≠ x := fun t => no ⟨y,k,t ▸ h⟩
  have m := minus b.site.g k
  obtain ⟨W,w,g⟩ := localDense b e i l (drop Y y) (fun _ t => u _ t.1)
    (by have := f.size; omega)
  apply f.miss ⟨_,w.1,?_⟩
  intro z v
  by_cases r : z=y
  · exact r.symm ▸ (h _ w.1).mp (w.2 _ ⟨j,ne⟩)
  exact g _ ⟨v,r⟩

theorem trans (b : Base D p q C P X) (e : Edge D p C Z) (f : Edge D p C Y)
    (g : Edge D p C U) (a : touches C Z Y) (l : touches C Y U) : touches C Z U := by
  obtain ⟨x,_,h⟩ := center b f
  obtain ⟨y,i,j⟩ := h Z e (symm a)
  obtain ⟨z,k,m⟩ := h U g l
  exact ⟨_,_,i,k,fun _ w => (j _ w).symm.trans (m _ w)⟩

theorem meet (z : Z x) (y : Y x) : touches C Z Y :=
  ⟨_,_,z,y,fun _ _ => Iff.rfl⟩

theorem closed (b : Base D p q C P X) (e : Edge D p C Z)
    (f : Edge D p C Y) (j : Y y) (u : zone D p C Z y) : touches C Z Y := by
  obtain ⟨U,g,t,i⟩ := u
  exact trans b e g f t (meet i j)

theorem unique (b : Base D p q C P X) (e : Edge D p C Z)
    (a : central D p C Z x) (w : C W) (n : ¬W x) (j : zone D p C Z y)
    (m : ¬W y) : col C x y := by
  obtain ⟨Y,f,t,i⟩ := j
  obtain ⟨U,g,k,l⟩ := blocker b w (f.use _ i) m
  obtain ⟨z,v,h⟩ := a U g (trans b e f g t (meet i k))
  by_cases r : z=y
  · exact r ▸ h
  exact (n ((h _ w).mpr (l _ ⟨v,r⟩))).elim

theorem constant (b : Base D p q C P X) (e : Edge D p C Z)
    (a : central D p C Z x) (w : single C Z x W) (t : single C Z x T) :
    FaceMix.agree (zone D p C Z) W T := by
  have i := avoid e.miss w
  have j := avoid e.miss t
  intro y v
  constructor
  · exact fun l => Classical.byContradiction fun n =>
      i ((unique b e a t.1 j v n _ w.1).mpr l)
  exact fun l => Classical.byContradiction fun n =>
    j ((unique b e a w.1 i v n _ t.1).mpr l)

theorem separate (b : Base D p q C P X) (e : Edge D p C Z) (f : Edge D p C Y)
    (n : ¬touches C Z Y) (x) (i : zone D p C Z x) (j : zone D p C Y x) : False := by
  obtain ⟨U,g,t,k⟩ := i
  exact n (trans b e g f t (symm (closed b f g k j)))

end FaceCluster
