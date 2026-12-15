import BicliqueBudget
namespace BiFreeze
open BicliqueBudget
open scoped Classical
variable {L R : Type}

noncomputable def card (D : List L) (P : L → Prop) := D.countP fun x => decide (P x)

theorem mono {D : List L} {P Q : L → Prop} (h : ∀ x ∈ D, P x → Q x) :
    card D P ≤ card D Q := by
  unfold card
  induction D with
  | nil => simp
  | cons x D ih =>
    have i := ih fun y m => h y (List.mem_cons_of_mem _ m)
    have j := h x (by simp)
    rw [List.countP_cons,List.countP_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> first | omega | exact (by solve | contradiction | exact False.elim (by apply ‹¬Q x›; exact j ‹P x›))

theorem rigidity {D : List L} {P Q : L → Prop} (h : ∀ x ∈ D, P x → Q x)
    (e : card D P = card D Q) : ∀ x ∈ D, Q x → P x := by
  intro x m q
  have h' := (List.perm_cons_erase m)
  have s : card (D.erase x) P ≤ card (D.erase x) Q :=
    mono (fun y n => h y (List.mem_of_mem_erase n))
  unfold card at *
  rw [h'.countP_eq,h'.countP_eq,List.countP_cons,List.countP_cons] at e
  by_cases p : P x
  · exact p
  simp [p,q] at e
  omega

def Feas (U : List L) (V : List R) (G : Graph L R) (a b : Nat)
    (X : L → Prop) (Y : R → Prop) : Prop :=
  (∀ x, X x → a ≤ card V (fun y => Y y ∧ G x y)) ∧
  (∀ y, Y y → b ≤ card U (fun x => X x ∧ G x y))

def Left (U : List L) (V : List R) (G : Graph L R) (a b : Nat) (x : L) :=
  ∃ X Y, Feas U V G a b X Y ∧ X x

def flip (G : Graph L R) : Graph R L := fun y x => G x y

def Frozen (U : List L) (V : List R) (G H : Graph L R) :=
  ∀ a b : Nat, 0 < a → 0 < b →
    (∀ x, Left U V G a b x ↔ Left U V H a b x) ∧
    (∀ y, Left V U (flip G) b a y ↔ Left V U (flip H) b a y)

theorem degreeSlice {U : List L} {V : List R} {G : Graph L R} {x : L} (m : x ∈ U)
    (a : Nat) : Left U V G a 1 x ↔ a ≤ card V (G x) := by
  constructor
  · rintro ⟨X,Y,h,u⟩
    exact Nat.le_trans (h.1 x u) (mono fun _ _ p => p.2)
  · intro k
    refine ⟨fun z => z = x,G x,⟨?_,?_⟩,rfl⟩
    · rintro z rfl
      exact Nat.le_trans k (mono fun _ _ p => ⟨p,p⟩)
    · intro y p
      exact List.countP_pos_iff.mpr ⟨x,m,by simp [p]⟩

theorem sameNat {a b : Nat} (h : ∀ k, 0 < k → (k ≤ a ↔ k ≤ b)) : a = b := by
  have p := h (a+1) (by omega)
  have q := h (b+1) (by omega)
  omega

theorem degrees {U : List L} {V : List R} {G H : Graph L R} (h : Frozen U V G H) :
    (∀ x ∈ U, card V (G x) = card V (H x)) ∧
    (∀ y ∈ V, card U (flip G y) = card U (flip H y)) := by
  constructor
  · intro x m
    apply sameNat
    intro k pos
    rw [← degreeSlice m,← degreeSlice m]
    exact (h k 1 pos (by decide)).1 x
  · intro y m
    apply sameNat
    intro k pos
    rw [← degreeSlice m,← degreeSlice m]
    exact (h 1 k (by decide) pos).2 y

theorem noInsertion {U : List L} {V : List R} {G H : Graph L R} (h : Frozen U V G H)
    (inc : ∀ x ∈ U, ∀ y ∈ V, G x y → H x y) :
    ∀ x ∈ U, ∀ y ∈ V, G x y ↔ H x y :=
  fun x m y n => ⟨inc x m y n,rigidity (inc x m) ((degrees h).1 x m) y n⟩

-- At least two toggles in every changed row.
theorem toggle {V : List R} {P Q : R → Prop} (e : card V P = card V Q)
    (ch : ∃ y ∈ V, ¬(P y ↔ Q y)) :
    2 ≤ card V (fun y => ¬(P y ↔ Q y)) := by
  have diff : ∀ A B : R → Prop, card V A = card V B →
      (∃ y ∈ V, ¬(A y ↔ B y)) → ∃ y ∈ V, A y ∧ ¬B y := by
    intro A B eq k
    apply Classical.byContradiction; intro bad
    have sub : ∀ x ∈ V, A x → B x := fun x m a =>
      Classical.byContradiction fun b => bad ⟨x,m,a,b⟩
    obtain ⟨y,m,no⟩ := k
    exact no ⟨sub y m,rigidity sub eq y m⟩
  obtain ⟨x,m,p,q⟩ := diff P Q e ch
  obtain ⟨y,n,r,s⟩ := diff Q P e.symm (by
    obtain ⟨z,l,w⟩ := ch; exact ⟨z,l,fun k => w k.symm⟩)
  have h : y ≠ x := by intro a; subst y; contradiction
  unfold card at *
  rw [(List.perm_cons_erase m).countP_eq,List.countP_cons]
  simp [p,q]; exact ⟨y,(List.mem_erase_of_ne h).mpr n,fun k => s (k.mpr r)⟩

theorem fullRight {U T : List L} {V : List R} {G H : Graph L R}
    (all : ∀ y, y ∈ V) (fr : Frozen (U++T) V G H)
    (same : ∀ x ∈ U, ∀ y, G x y ↔ H x y) :
    right G T = right H T := by
  funext y; apply propext
  have e := (degrees fr).2 y (all y)
  have f : card U (flip G y) = card U (flip H y) :=
    List.countP_congr (fun x m => by simp [flip,same x m y])
  unfold card at e f
  rw [List.countP_append,List.countP_append,f] at e
  unfold right
  change (∀ x ∈ T, flip G y x) ↔ (∀ x ∈ T, flip H y x)
  have w (P : L → Prop) : (∀ x ∈ T, P x) ↔ card T P = T.length := by
    simp only [card,List.countP_eq_length,decide_eq_true_eq]
  rw [w,w]
  unfold card
  rw [Nat.add_left_cancel e]

theorem full_mem (xs : List L) : xs ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨xs,ih,rfl⟩)

theorem sub {xs S : List L} (m : S ∈ subsets xs) : S.Sublist xs := by
  induction xs generalizing S with
  | nil => simp [subsets] at m; subst S; exact .slnil
  | cons x xs ih =>
    rcases List.mem_append.mp m with a|a
    · exact (ih a).cons x
    obtain ⟨Y,k,rfl⟩ := List.mem_map.mp a
    exact (ih k).cons₂ x

theorem sameFull {U T X : List L} {G H : Graph L R}
    (all : ∀ x, x ∈ U++T) (same : ∀ x ∈ U, ∀ y, G x y ↔ H x y)
    (eq : right G T = right H T) (subX : X ⊆ U) : loss G H (T++X) = 2 := by
  have r : right G (T++X) = right H (T++X) := by
    funext y; apply propext
    have h : right G X y ↔ right H X y :=
      ⟨fun u x m => (same x (subX m) y).mp (u x m),fun u x m => (same x (subX m) y).mpr (u x m)⟩
    have app (A : Graph L R) : right A (T++X) y ↔ right A T y ∧ right A X y := by
      simp only [right,List.forall_mem_append]
    rw [app,app,eq,h]
  have go (A B : Graph L R) (e : right A (T++X) = right B (T++X))
      (st : ∀ x ∈ U, ∀ y, A x y ↔ B x y) (h : Closed A (T++X)) : Closed B (T++X) := by
    intro x adj
    rcases List.mem_append.mp (all x) with m|m
    · exact h x (fun y v => (st x m y).mpr (adj y (e ▸ v)))
    · exact List.mem_append_left _ m
  have c : Closed G (T++X) ↔ Closed H (T++X) :=
    ⟨go G H r same,go H G r.symm (fun x m y => (same x m y).symm)⟩
  by_cases z : Closed G (T++X)
  · simp [loss,r,z,c.mp z]
  · simp [loss,r,z,mt c.mpr z]

theorem totalSplit {α : Type} [DecidableEq α] (f : α → Nat) (y : α) (xs : List α) :
    total f xs = total (fun x => if x=y then f x else 0) xs +
                 total (fun x => if x=y then 0 else f x) xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [total,total,total,ih]
    split <;> omega

theorem bucket {U T X : List L} {G H : Graph L R}
    (all : ∀ x, x ∈ U++T) (same : ∀ x ∈ U, ∀ y, G x y ↔ H x y)
    (eq : right G T = right H T) (subX : X ⊆ U) (wide : Wide T) (len : 2 ≤ T.length) :
    4 ≤ total (fun Y => loss G H (Y++X)) (subsets T) := by
  let f := fun Y : List L => loss G H (Y++X)
  let r := fun Y : List L => if Y=T then 0 else f Y
  have top := one (fun Y => if Y=T then f Y else 0) (full_mem T)
  have tt : f T = 2 := sameFull all same eq subX
  simp only [if_pos rfl, tt,if_true] at top
  rw [totalSplit f T]
  refine Nat.add_le_add (show 2 ≤ _ from top) (show 2 ≤ _ from ?_)
  change 2 ≤ total r (subsets T)
  have en : ([] : List L) ≠ T := by intro e; subst T; simp at len
  have er : right G X = right H X := by
    funext y; apply propext
    exact ⟨fun u x m => (same x (subX m) y).mp (u x m),fun u x m => (same x (subX m) y).mpr (u x m)⟩
  by_cases both : Closed G X ∧ Closed H X
  · have h := one r (empty_mem T)
    simpa [r,en,f,loss,both.1,both.2,er] using h
  have base : 1 ≤ r [] := by
    simp only [r,en,if_false,f,List.nil_append,loss,er]
    split <;> split <;> simp_all
  have k : ∃ y ∈ T, ¬Closed G (y::X) ∨ ¬Closed H (y::X) := by
    by_cases a : Closed G X
    · obtain ⟨y,hy,z⟩ := second wide (fun b => both ⟨a,b⟩ : ¬Closed H X)
      exact ⟨y,hy,.inr z⟩
    · obtain ⟨y,hy,z⟩ := second wide a
      exact ⟨y,hy,.inl z⟩
  obtain ⟨y,hy,z⟩ := k
  have ne : [y] ≠ T := by intro e; subst T; simp at len
  have b : 1 ≤ r [y] := by
    simp only [r,ne,if_false,f,List.cons_append,List.nil_append,loss]
    rcases z with z|z <;> simp [z] <;> omega
  exact Nat.le_trans (Nat.add_le_add base b) (two r (empty_mem T) (single_mem hy) (by simp))

theorem frozenUpper {U T : List L} {V : List R} {G H : Graph L R}
    (all : ∀ x, x ∈ U++T) (vr : ∀ y, y ∈ V)
    (same : ∀ x ∈ U, ∀ y, G x y ↔ H x y) (fr : Frozen (U++T) V G H)
    (wide : Wide T) (len : 2 ≤ T.length) :
    changed G H U T + 2^U.length * 4 ≤ 2 * 2^(U.length + T.length) := by
  have eq := fullRight vr fr same
  have ss : ∀ X ∈ subsets U, X ⊆ U := fun _ m => (sub m).subset
  unfold changed
  rw [Nat.pow_add,← size U,← size T,Nat.mul_comm 2,Nat.mul_assoc]
  generalize subsets U = xs at ss ⊢
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have b := bucket all same eq (ss x (by simp)) wide len
    have p := complement_sum G H x (subsets T)
    rw [Nat.mul_comm 2] at p
    have i := ih fun X m => ss X (List.mem_cons_of_mem _ m)
    rw [total,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

noncomputable def edits (U : List L) (V : List R) (G H : Graph L R) :=
  total (fun x => card V (fun y => ¬(G x y ↔ H x y))) U

theorem rowBudget {U T : List L} {V : List R} {G H : Graph L R}
    (fr : Frozen (U++T) V G H)
    (ch : ∀ x ∈ T, ∃ y ∈ V, ¬(G x y ↔ H x y)) :
    2*T.length ≤ edits (U++T) V G H := by
  have st : ∀ x ∈ T, 2 ≤ card V (fun y => ¬(G x y ↔ H x y)) :=
    fun x m => toggle ((degrees fr).1 x (List.mem_append_right _ m)) (ch x m)
  clear fr ch
  unfold edits
  induction U with
  | cons u us ih => rw [List.cons_append,total]; omega
  | nil =>
    rw [List.nil_append]
    induction T with
    | nil => simp
    | cons x xs ih =>
      have a := st x (by simp)
      have b := ih fun z m => st z (List.mem_cons_of_mem _ m)
      rw [total,List.length_cons]; omega

#print axioms noInsertion
#print axioms frozenUpper
#print axioms rowBudget
end BiFreeze
