import FaceCritical
import FaceRate

namespace FaceRows
open DeltaFamily FaceCount FaceProduct FaceBranch FaceDeficit FaceCritical Cone
open FaceCube (used tops)
open Mass (num)
variable {V : Type} {C P : Family V} {D : List V} {Z A X W T : SetOf V}
  {p d q m n : Nat} {x y : V}

/-- Keep the prefix inside each row. d counts the remaining object positions. -/
structure Site (D : List V) (p d q : Nat) (C P : Family V) (X : SetOf V) : Prop where
  g : Ground D
  hp : 3 ≤ p
  her : hereditary P
  width : bounded D p P
  ne : ∃ W, C W
  ok : ∀ W, C W → maximal P W ∧ sub X W
  size : ∀ W, C W → num D W = num D X + d + q
  sup : supported D d C

theorem anti (s : Site D p d q C P X) (W T) (w : C W) (t : C T) (i : sub W T) :
    W=T := antisym i ((s.ok _ w).1.2 _ (s.ok _ t).1.1 i)

theorem easy (s : Site D p d q C P X) : Many (d+3) C := by
  obtain ⟨W,w⟩ := s.ne
  exact BlockTools.mono (fun _ t => t.1) (greedy s.g (anti s) s.sup
    (X:=fun _ => False) ⟨W,w,fun _ k => k.elim⟩ (by
      have z : num D (fun _ : V => False) = 0 := by simp [num,MoonBound.inside]
      omega))

theorem minus (g : Ground D) (i : Z x) : num D (drop Z x)+1 = num D Z :=
  FrozenBound.minus g.nd _ _ (g.all _) i

theorem avoid (b : ¬occurs C Z) (a : single C Z x W) : ¬W x := by
  intro v
  apply b ⟨_,a.1,?_⟩
  intro y j
  by_cases e : y=x
  · exact e.symm ▸ v
  exact a.2 _ ⟨j,e⟩

theorem pin (s : Site D p d q C P X) (t : minimal C Z)
    (i : Z x) (e : num D Z = m+1) (le : m ≤ d) :
    Site D p (d-m) q (single C Z x) P (union X (drop Z x)) := by
  have k := minus s.g i
  have dis (y) (a : X y) (b : drop Z x y) : False := by
    obtain ⟨W,w,l⟩ := t.2 _ b.1
    exact avoid t.1 ⟨w,l⟩ ((s.ok _ w).2 _ a)
  have sz : num D (union X (drop Z x)) = num D X + num D (drop Z x) :=
    Nat.le_antisymm (Mass.union D fun _ _ u => u)
      (Mass.disj D (fun _ _ => dis _) (fun _ _ => Or.inl) (fun _ _ => Or.inr))
  refine ⟨s.g,s.hp,s.her,s.width,t.2 _ i,fun _ w => ⟨(s.ok _ w.1).1,
    fun _ a => a.elim ((s.ok _ w.1).2 _) (w.2 _)⟩,?_,?_⟩
  · intro W w
    rw [sz,(s.size _ w.1)]
    omega
  rintro T ⟨W,⟨w,u⟩,v⟩ a
  have l : num D (union (drop Z x) T) ≤ num D (drop Z x)+num D T :=
    Mass.union D fun _ _ z => z
  have z := s.sup (union (drop Z x) T) ⟨_,w,fun _ r => r.elim (u _) (v _)⟩ (by omega)
  exact BlockTools.mono (fun _ j => ⟨⟨j.1,fun _ h => j.2 _ (.inl h)⟩,
    fun _ h => j.2 _ (.inr h)⟩) z

theorem lowerTwo (g : Ground D) (ne : ∃ W, C W) (u : sub Z (used C))
    (bad : ¬occurs C Z) : 2 ≤ num D Z := by
  obtain ⟨A,a⟩ := ne
  have f (W) (w : C W) : ∃ x, Z x ∧ ¬W x := by
    apply Classical.byContradiction
    exact fun l => bad ⟨_,w,fun _ i => Classical.byContradiction fun j => l ⟨_,i,j⟩⟩
  obtain ⟨x,i,_⟩ := f _ a
  obtain ⟨B,b,j⟩ := u _ i
  obtain ⟨y,k,l⟩ := f _ b
  have := Mass.one (g.all y) (show drop Z x y from ⟨k,fun e => l (e.symm ▸ j)⟩)
  have := minus g i
  omega

theorem obstruct (s : Site D p d q C P X) (w : C W) (v : used C x) (a : ¬W x) :
    ∃ Z, sub Z (used C) ∧ ¬P Z ∧ num D Z ≤ p ∧ Z x ∧ sub (drop Z x) W := by
  have b : ¬P (put W x) := fun t => a ((s.ok _ w).1.2 _ t (fun _ y => .inl y) _ (.inr rfl))
  obtain ⟨Z,l,i,j⟩ := s.width _ b
  have z : Z x := by
    apply Classical.byContradiction
    intro n
    exact j (s.her _ _ (fun _ t => (i _ t).resolve_right (fun e => n (e ▸ t))) (s.ok _ w).1.1)
  refine ⟨Z,?_,j,l,z,fun _ t => (i _ t.1).resolve_right t.2⟩
  intro y t
  rcases i _ t with h|rfl
  · exact ⟨_,w,h⟩
  exact v

theorem differ (s : Site D p d q C P X) (w : C W) (t : C T) (e : W ≠ T) :
    ∃ x, W x ∧ ¬T x := by
  apply Classical.byContradiction
  exact fun b => e (anti s _ _ w t (fun _ j => Classical.byContradiction fun i => b ⟨_,j,i⟩))

theorem physical (s : Site D p d q C P X) :
    ∃ Z, sub Z (used C) ∧ ¬P Z ∧ num D Z ≤ p := by
  obtain ⟨W,T,w,t,e⟩ := HubTruss.pair (BlockTools.weaken (by omega) (easy s))
  obtain ⟨x,i,j⟩ := differ s w t e
  obtain ⟨Z,u,n,b,_⟩ := obstruct s t ⟨_,w,i⟩ j
  exact ⟨Z,u,n,b⟩

theorem missing (s : Site D p d q C P X) (n : ¬P Z) : ¬occurs C Z :=
  fun ⟨_,w,i⟩ => n (s.her _ _ i (s.ok _ w).1.1)

theorem sum (g : Ground D) (bad : ¬occurs C Z) (pos : 0 < n)
    (count : ∀ x, Z x → Many n (single C Z x)) :
    Many (num D Z*n) (fun W => ∃ x, Z x ∧ single C Z x W) := by
  obtain ⟨f,u,v⟩ := enumerate g Z
  have h := multiply (Q:=fun i => single C Z (f i)) pos (fun i => count _ (u i)) (by
    intro i j W a b
    exact v _ _ (Classical.byContradiction fun e => avoid bad a (b.2 _ ⟨u _,e⟩)))
  exact BlockTools.mono (fun _ a => a.elim fun i b => ⟨_,u i,b⟩) h

theorem total {R : Family V} (g : Ground D) (bad : ¬occurs R Z) (pos : 0 < n)
    (count : ∀ x, Z x → Many n (single R Z x)) : Many (num D Z*n) R :=
  BlockTools.mono (fun _ a => a.elim fun _ b => b.2.1) (sum g bad pos count)

theorem critical (s : Site D p d q C P X) (e : d+2=p) :
    Many (FaceRate.price (p-1) q (d+2)) C := by
  subst p
  rw [show d+2-1=d+1 by omega,FaceRate.critical (by have := s.hp; omega)]
  have a := FaceCritical.critical s.g s.her s.width (fun W w => (s.ok _ w).1) s.sup
    s.ne (fun W w => ⟨s.size _ w,(s.ok _ w).2⟩)
  split
  · rcases a with f|⟨f,_⟩ <;> exact BlockTools.weaken (by omega) f
  rcases a with f|⟨_,h⟩
  · exact f
  omega

theorem rows {C : Family V} {X : SetOf V} {d : Nat} (s : Site D p d q C P X) :
    Many (FaceRate.price (p-1) q (d+2)) C := by
  have hp := s.hp
  by_cases l : d+2 ≤ p-1
  · rw [FaceRate.before (by omega) l]
    exact easy s
  by_cases k : d+2 = p
  · exact critical s k
  obtain ⟨Y,u,b,h⟩ := physical s
  obtain ⟨Z,i,t⟩ := minimalIn s.g (missing s b)
  have a := lowerTwo s.g s.ne (comp i u) t.1
  have y := Mass.mono D (fun x _ => i x)
  let c := num D Z - 1
  have ce : num D Z = c+1 := by dsimp [c]; omega
  have count (x) (j : Z x) : Many (FaceRate.price (p-1) q (d-c+2)) (single C Z x) :=
    rows (pin s t j ce (by omega))
  have v := FaceRate.step (q:=q) (n:=d-c+2) (b:=p-1) (c:=c) (by omega) (by omega) (by omega)
  rw [show d-c+2+c=d+2 by omega,←ce] at v
  exact BlockTools.weaken v (total s.g t.1 (FaceRate.positive (by omega)) count)
termination_by d
decreasing_by omega
end FaceRows
