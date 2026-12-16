import FaceThin

namespace FaceAdjoin
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Incidence Cone FaceThin
open FaceBlocks (merge left right both ground unionGround nil)
open Mass (num)
variable {V : Type} {D : List V} {P C : Family V} {X T E : SetOf V}
  {b r s k w n : Nat} {i j : Fin b} {Y : SetOf (V ⊕ Fin b)}

def domain (D : List V) (b : Nat) := both D (List.finRange b)
def one (i : Fin b) : SetOf (Fin b) := fun j => j=i
def mark (X : SetOf V) (i : Fin b) := merge X (one i)
def bare (X : SetOf V) (b : Nat) := merge X (nil (Fin b))
def slot (Z : SetOf (Fin b)) := ∀ i j, Z i → Z j → i=j
def join (P : Family V) (b : Nat) : Family (V ⊕ Fin b) :=
  fun Y => P (left Y) ∧ slot (right Y)

theorem grd (g : Ground D) (b : Nat) : Ground (domain D b) := unionGround g (ground b)

theorem unique (h : slot (right Y)) (t : right Y i) : Y = mark (left Y) i := by
  funext z; apply propext
  cases z with
  | inl x => exact Iff.rfl
  | inr j => exact ⟨fun u => h j i u t,fun e => (show j=i from e).symm ▸ t⟩

theorem empty (h : ¬∃ i, right Y i) : Y = bare (left Y) b := by
  funext z; apply propext
  cases z with
  | inl x => exact Iff.rfl
  | inr j => exact ⟨fun u => (h ⟨j,u⟩).elim,False.elim⟩

theorem through : sub (mark X i) Y ↔ sub X (left Y) ∧ right Y i := by
  refine ⟨fun u => ⟨fun _ => u (.inl _),u (.inr i) rfl⟩,?_⟩
  rintro ⟨l,p⟩ (x|j) t
  · exact l x t
  exact (show j=i from t).symm ▸ p

theorem bareSub : sub (bare X b) Y ↔ sub X (left Y) := by
  refine ⟨fun u _ => u (.inl _),?_⟩
  rintro h (x|j) t
  · exact h _ t
  exact False.elim t

theorem inj (a : mark X i=mark T j) : X=T ∧ i=j := through.mp
  (show sub (mark X i) (mark T j) from a ▸ reflSub _)
  |>.imp (fun h => antisym h ((through.mp (show sub (mark T j) (mark X i) from a ▸ reflSub _)).1)) id

theorem marks (D : List V) (X : SetOf V) (i : Fin b) :
    num (domain D b) (mark X i)=num D X+1 := by
  unfold domain
  rw [FaceBlocks.add]
  have z : num (List.finRange b) (one i)=1 :=
    Nat.le_antisymm (Mass.solo (ground b).nd (fun _ _ t => t))
      (Mass.one ((ground b).all i) rfl)
  change num D X+num (List.finRange b) (one i)=_
  rw [z]

theorem blanks (D : List V) (X : SetOf V) (b : Nat) :
    num (domain D b) (bare X b)=num D X := by
  unfold domain; rw [FaceBlocks.add]
  change num D X+num (List.finRange b) (nil _)=_
  rw [FaceBlocks.zero,Nat.add_zero]

theorem marked : join P b (mark X i) ↔ P X :=
  ⟨And.left,fun t => ⟨t,fun _ _ a l => (show _=i from a).trans (Eq.symm l)⟩⟩

theorem her (h : hereditary P) : hereditary (join P b) :=
  fun _ _ l a => ⟨h _ _ (fun _ => l (.inl _)) a.1,fun _ _ i j => a.2 _ _ (l (.inr _) i) (l (.inr _) j)⟩

theorem width (g : Ground D) (u : bounded D w P) (hw : 2 ≤ w) :
    bounded (domain D b) w (join P b) := by
  intro Y n
  by_cases t : P (left Y)
  · obtain ⟨i,f⟩ := Classical.not_forall.mp (show ¬slot (right Y) from fun h => n ⟨t,h⟩)
    obtain ⟨j,f⟩ := Classical.not_forall.mp f
    obtain ⟨a,f⟩ := Classical.not_imp.mp f
    obtain ⟨v,d⟩ := Classical.not_imp.mp f
    let A := put (nil (V ⊕ Fin b)) (.inr i)
    refine ⟨put A (.inr j),?_,?_,fun l => d (l.2 i j (.inl (.inr rfl)) (.inr rfl))⟩
    · have x := FaceDyadic.insertBound (grd g b) A (.inr j)
      unfold A at x
      rw [plus (grd g b) (nil _) (x:=Sum.inr i) (fun h => h),FaceBlocks.zero] at x
      unfold A; omega
    intro z e
    rcases e with ((m|rfl)|rfl)
    · exact m.elim
    · exact a
    exact v
  obtain ⟨A,h,l,v⟩ := u _ t
  exact ⟨bare A b,by rwa [blanks],bareSub.mpr l,fun p => v p.1⟩

theorem cap (h : limit D s P) : limit (domain D b) (s+1) (join P b) := by
  intro Y t
  by_cases a : ∃ i, right Y i
  · obtain ⟨i,v⟩ := a
    rw [unique t.2 v,marks]
    exact Nat.succ_le_succ (h _ t.1)
  rw [empty a,blanks]
  exact Nat.le_succ_of_le (h _ t.1)

theorem full (h : limit D s P) (p : join P b Y) (l : num (domain D b) Y=s+1) :
    ∃ T i, Y=mark T i ∧ P T ∧ num D T=s := by
  by_cases a : ∃ i, right Y i
  · obtain ⟨i,v⟩ := a
    have e := unique p.2 v
    rw [e,marks] at l
    exact ⟨_,_,e,p.1,Nat.succ.inj l⟩
  rw [empty a,blanks] at l
  have := h _ p.1; omega

theorem maximalMark : maximal (join P b) (mark X i) ↔ maximal P X := by
  constructor
  · intro t
    refine ⟨t.1.1,fun T p l x u => t.2 (mark T i) (marked.mpr p) (through.mpr ⟨l,rfl⟩) (.inl x) u⟩
  intro t
  refine ⟨marked.mpr t.1,?_⟩
  intro Y p l
  have v := through.mp l
  rw [unique p.2 v.2]
  exact through.mpr ⟨t.2 _ p.1 v.1,rfl⟩

theorem count (i : Fin b) :
    Many n (birth (join P b) (mark E i)) ↔ Many n (birth P E) := by
  have e (X) : birth (join P b) (mark E i) (mark X i) ↔ birth P E X := by
    rw [birthIff,birthIff,maximalMark,through]; exact and_congr_right' ⟨And.left,fun l => ⟨l,rfl⟩⟩
  constructor
  · apply mapMany (fun Y X => Y=mark X i) _ (fun _ _ _ a t => a.trans t.symm)
    intro Y p
    have eq := unique p.1.1.2 (through.mp (birthIff.mp p).2).2
    exact ⟨_,(e _).mp (eq ▸ p),eq⟩
  apply mapMany (fun X Y => mark X i=Y) _ (fun _ _ _ a t => (inj (a.trans t.symm)).1)
  exact fun X u => ⟨_,(e _).mpr u,rfl⟩

/-- A replacement is available for any lost candidate, even a short one. -/
def safe (P : Family V) (E : SetOf V) :=
  ∀ T, birth P E T → ∀ x, E x → ∃ W, old P E W ∧ sub (drop T x) W ∧ ¬sub W (drop T x)

theorem start (P : Family V) : safe P (nil V) := fun _ _ _ u => u.elim

theorem keep (a : safe P E) (i : Fin b) (hb : 2 ≤ b) :
    safe (join P b) (mark E i) := by
  intro Y t
  have e := unique t.1.1.2 (through.mp (birthIff.mp t).2).2
  generalize left Y = X at e
  subst Y
  have f : birth P E X := birthIff.mpr ⟨maximalMark.mp t.1,(through.mp (birthIff.mp t).2).1⟩
  rintro (x|j) h
  · obtain ⟨W,p,u,n⟩ := a _ f x h
    refine ⟨mark W i,⟨marked.mpr p.1,fun z => p.2 (through.mp z).1⟩,?_,?_⟩
    · rintro (y|l) z
      · exact u y ⟨z.1,fun v => z.2 (by rw [v])⟩
      exact z.1
    exact fun q => n (fun y r => ⟨(q (.inl y) r).1,fun v => (q (.inl y) r).2 (by rw [v])⟩)
  have r : j=i := h
  subst j
  obtain ⟨j,d⟩ : ∃ j : Fin b, i ≠ j := by
    by_cases v : i.val=0
    · exact ⟨⟨1,by omega⟩,fun t => by have := congrArg Fin.val t; simp [v] at this⟩
    exact ⟨⟨0,by omega⟩,fun t => v (congrArg Fin.val t)⟩
  refine ⟨mark X j,⟨marked.mpr f.1.1,fun v => d (through.mp v).2⟩,?_,?_⟩
  · rintro (y|l) z
    · exact z.1
    exact (z.2 (congrArg Sum.inr (show l=i from z.1))).elim
  exact fun q => d.symm (q (.inr j) rfl).1
end FaceAdjoin
