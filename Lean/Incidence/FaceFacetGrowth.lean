import FaceScarce

namespace FaceFacetGrowth
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceMass FaceFront FaceConflict Cone
open FaceCube (compat used)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C P : Family V}
  {X U W : SetOf V} {x y : V} {d m q k c b t : Nat}

def sectionRows (C : Family V) (X : SetOf V) : Family V := fun T => C T ∧ sub X T

theorem restrictRows (s : Node D C (FaceBlocks.nil V) d q k) (w : C W)
    (j : sub X W) (n : num D X+t=d) : Node D (sectionRows C X) X t q k := by
  refine ⟨⟨s.sup.g,s.sup.hk,⟨_,w,j⟩,fun _ _ a b => s.sup.anti _ _ a.1 b.1,?_⟩,?_⟩
  · rintro Y ⟨T,⟨p,v⟩,u⟩ h
    have l : num D (union X Y) ≤ num D X + num D Y :=
      Mass.union D (fun _ _ z => z)
    have z := s.sup.rows (union X Y) ⟨T,p,fun _ a => a.elim (v _) (u _)⟩ (by omega)
    exact BlockTools.mono (fun _ a => ⟨⟨a.1,fun _ i => a.2 _ (.inl i)⟩,fun _ i => a.2 _ (.inr i)⟩) z
  rintro T ⟨p,v⟩
  exact ⟨v,by rw [(FaceSpread.rows s _ p).2]; omega⟩

/-- Charge a facet only for points it actually contains, including short facets. -/
theorem charge (D : List V) (Ω : List (SetOf V)) (l : limit D m P)
    (low : ∀ x, U x → t ≤ num Ω (pin (maximal P) x)) :
    num D U*t ≤ num Ω (maximal P)*m := by
  let f := fun x T => @ite Nat (pin (maximal P) x T) (Classical.propDecidable _) 1 0
  have s (x) : (if U x then 1 else 0)*t ≤ sum Ω (f x) := by
    rw [show sum Ω (f x) = num Ω (pin (maximal P) x) from indicator _ _]
    by_cases h : U x
    · simpa [h] using low x h
    simp [h]
  have a (T) : sum D (fun x => f x T) ≤ (if maximal P T then 1 else 0)*m := by
    rw [show sum D (fun x => f x T) = num D (fun x => maximal P T ∧ T x) from indicator _ _]
    by_cases h : maximal P T
    · simpa [h] using l T h.1
    simp [h,num,MoonBound.inside]
  have v := FaceMass.compare (D:=D) s
  rw [scale,indicator,FaceMass.flip] at v
  have z := FaceMass.compare (D:=Ω) a
  rw [scale,indicator] at z
  exact Nat.le_trans v z

theorem branch (g : Ground D) (o : Ground Ω) (a : group P U) (n : num D U=c)
    (pos : 0 < t) (low : ∀ x, U x → t ≤ num Ω (pin (maximal P) x)) :
    c*t ≤ num Ω (fun T => maximal P T ∧ ∃ x, U x ∧ T x) := by
  obtain ⟨f,i,inj⟩ := (many g).mpr (Nat.le_of_eq n.symm)
  have h := multiply pos (Q:=fun y => pin (maximal P) (f y))
    (fun v => (many o).mpr (low _ (i v))) (fun x y W p r =>
      inj _ _ (a _ _ (i x) (i y) ⟨W,p.1.1,p.2,r.2⟩))
  apply (many o).mp
  exact BlockTools.mono (fun _ j => by obtain ⟨y,v⟩ := j; exact ⟨v.1,_,i y,v.2⟩) h

theorem blockers (g : Ground D) (cl : ColorLayer.pairwise P) (w : maximal P W)
    (L : List V) (h : ∀ x ∈ L, used P x ∧ ¬W x) :
    ∃ X, sub X W ∧ num D X ≤ L.length ∧ ∀ x ∈ L, ∃ y, X y ∧ ¬compat P x y := by
  induction L with
  | nil => exact ⟨FaceBlocks.nil _,fun _ a => a.elim,by rw [FaceBlocks.zero]; simp,by simp⟩
  | cons a L ih =>
    obtain ⟨X,i,n,u⟩ := ih (fun x p => h x (List.mem_cons_of_mem _ p))
    obtain ⟨v,j⟩ := h a (by simp)
    obtain ⟨y,t,b⟩ := FaceCube.force cl w v j
    have e := FaceDyadic.insertBound g X y
    refine ⟨put X y,fun _ z => z.elim (i _) (fun r => r.symm ▸ t),by simp; omega,?_⟩
    intro x r
    rcases List.mem_cons.mp r with rfl|r
    · exact ⟨_,.inr rfl,b⟩
    obtain ⟨z,l,s⟩ := u x r
    exact ⟨_,.inl l,s⟩

theorem missed (hb : 0 < b) (o : Ground Ω) (cl : ColorLayer.pairwise P)
    (ok : ∀ T, C T → maximal P T) (s : Node D C (FaceBlocks.nil V) d q k)
    (lo : b^q < k) (lim : limit D (d+q) P) (big : b+1 ≤ d)
    (a : group P U) (n : num D U=b+1) (u : sub U (used C))
    (w : C W) (skip : ∀ x, U x → ¬W x)
    (pos : 0 < t) (low : ∀ x, U x → t ≤ num Ω (pin (maximal P) x)) :
    (b+1)*t + (b+1)^(d-(b+1)-3*(q*b))*k ≤ num Ω (maximal P) := by
  have g := s.sup.g
  obtain ⟨X,j,r,h⟩ := blockers g cl (ok _ w) (MoonBound.inside D U) (by
    intro x i
    have v := (Mass.mem.mp i).2
    obtain ⟨T,p,l⟩ := u _ v
    exact ⟨⟨_,(ok _ p).1,l⟩,skip _ v⟩)
  change num D X ≤ num D U at r
  have l := restrictRows s w j (t:=d-num D X) (by omega)
  have e := FaceScarce.active hb o cl (fun _ t => ok _ t.1) l lo (by
    rw [show num D X+(d-num D X+q)=d+q by omega]; exact lim)
  have v := Nat.le_trans (Nat.mul_le_mul_right k
    (Nat.pow_le_pow_right (Nat.succ_pos b)
      (show d-(b+1)-3*(q*b) ≤ d-num D X-3*(q*b) by omega))) e
  apply Nat.le_trans (Nat.add_le_add (branch g o a n pos low) v)
  apply Mass.disj Ω _ (fun _ _ i => i.1) (fun _ _ i => ok _ i.1)
  rintro T _ ⟨z,x,i,p⟩ y
  obtain ⟨f,v,bad⟩ := h _ (Mass.mem.mpr ⟨g.all _,i⟩)
  exact bad ⟨_,z.1,p,y.2 _ v⟩
end FaceFacetGrowth
