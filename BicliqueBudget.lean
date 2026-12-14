import Std
namespace BicliqueBudget
open scoped Classical
variable {L R : Type}
abbrev Graph (L R : Type) := L → R → Prop

-- Edges of the original bipartite graph, not the complement.
def right (G : Graph L R) (X : List L) (r : R) : Prop :=
  ∀ x ∈ X, G x r

def Closed (G : Graph L R) (X : List L) : Prop :=
  ∀ x, (∀ r, right G X r → G x r) → x ∈ X

def MaxPair (G : Graph L R) (X : List L) (Y : R → Prop) : Prop :=
  (∀ x ∈ X, ∀ r, Y r → G x r) ∧
  (∀ x, (∀ r, Y r → G x r) → x ∈ X) ∧
  (∀ r, right G X r → Y r)

theorem projection (G : Graph L R) (X : List L) (Y : R → Prop) :
    MaxPair G X Y ↔ Closed G X ∧ Y = right G X := by
  constructor
  · rintro ⟨edges,h,k⟩
    have e : Y = right G X :=
      funext fun r => propext ⟨fun hr x hx => edges x hx r hr, k r⟩
    subst Y
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨fun x hx _ hr => hr x hx,h,fun _ a => a⟩

noncomputable def loss (G H : Graph L R) (X : List L) : Nat :=
  (if Closed G X then 0 else 1) + (if Closed H X then 0 else 1) +
  (if Closed G X ∧ Closed H X ∧ right G X = right H X then 2 else 0)

noncomputable def delta (G H : Graph L R) (X : List L) := 2 - loss G H X

theorem loss_le (G H : Graph L R) (X : List L) : loss G H X ≤ 2 := by
  unfold loss
  split <;> split <;> split <;> simp_all

def subsets : List L → List (List L)
  | [] => [[]]
  | x::xs => subsets xs ++ (subsets xs).map (x :: ·)

theorem size (xs : List L) : (subsets xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem empty_mem (xs : List L) : [] ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih => simp [subsets,ih]

theorem single_mem {x : L} {xs : List L} (h : x ∈ xs) : [x] ∈ subsets xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨[],empty_mem _,rfl⟩)
    · exact List.mem_append_left _ (ih h)

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + total f xs

theorem one {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) :
    f x ≤ total f xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem two {α : Type} (f : α → Nat) {x y : α} {xs : List α}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) : f x + f y ≤ total f xs := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rw [total]
    rcases List.mem_cons.mp hx with rfl|h
    · have := one f ((List.mem_cons.mp hy).resolve_left (Ne.symm ne)); omega
    rcases List.mem_cons.mp hy with rfl|k
    · have := one f h; omega
    · have := ih h k; omega

def Wide (T : List L) := ∀ x : L, ∃ y ∈ T, y ≠ x

-- Losing a closure at the empty mask forces a second missing projection.
theorem second {G : Graph L R} {X T : List L} (w : Wide T) (h : ¬ Closed G X) :
    ∃ y ∈ T, ¬ Closed G (y::X) := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro x adj
  obtain ⟨y,hy,ne⟩ := w x
  have hc : Closed G (y::X) := Classical.byContradiction fun a => hn ⟨y,hy,a⟩
  exact (List.mem_cons.mp (hc x fun r hr => adj r fun z hz =>
    hr z (List.mem_cons_of_mem _ hz))).resolve_left (Ne.symm ne)

theorem bucket_loss (G H : Graph L R) (X T : List L) (eq : right G X = right H X) :
    (if Wide T then 2 else 1) ≤ total (fun Y => loss G H (Y ++ X)) (subsets T) := by
  let f := fun Y : List L => loss G H (Y ++ X)
  have base : 1 ≤ f [] := by
    simp only [f,List.nil_append,loss,eq]
    split <;> split <;> simp_all
  have h := one f (empty_mem T)
  by_cases w : Wide T
  · rw [if_pos w]
    by_cases both : Closed G X ∧ Closed H X
    · have b : f [] = 2 := by simp [f,loss,both.1,both.2,eq]
      exact b ▸ h
    have k : ∃ y ∈ T, ¬Closed G (y::X) ∨ ¬Closed H (y::X) := by
      by_cases a : Closed G X
      · obtain ⟨y,hy,z⟩ := second w (fun b => both ⟨a,b⟩ : ¬Closed H X)
        exact ⟨y,hy,.inr z⟩
      · obtain ⟨y,hy,z⟩ := second w a
        exact ⟨y,hy,.inl z⟩
    obtain ⟨y,hy,z⟩ := k
    have b : 1 ≤ f [y] := by
      simp only [f,List.cons_append,List.nil_append,loss]
      rcases z with z|z <;> simp [z] <;> omega
    exact Nat.le_trans (Nat.add_le_add base b) (two f (empty_mem T) (single_mem hy) (by simp))
  · rw [if_neg w]; exact Nat.le_trans base h

theorem complement_sum (G H : Graph L R) (X : List L) (ys : List (List L)) :
    total (fun Y => delta G H (Y ++ X)) ys + total (fun Y => loss G H (Y ++ X)) ys =
    2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [total,total,List.length_cons]
    have := loss_le G H (y++X)
    unfold delta at *
    omega

noncomputable def changed (G H : Graph L R) (U T : List L) :=
  total (fun X => total (fun Y => delta G H (Y ++ X)) (subsets T)) (subsets U)

theorem budget (G H : Graph L R) (U T : List L)
    (same : ∀ x ∈ U, ∀ r, G x r ↔ H x r) :
    changed G H U T + 2^U.length * (if Wide T then 2 else 1) ≤
      2 * 2^(U.length + T.length) := by
  have sub : ∀ X ∈ subsets U, ∀ x ∈ X, x ∈ U := by
    clear same
    induction U with
    | nil => simp [subsets]
    | cons u us ih =>
      intro X a x b
      rcases List.mem_append.mp a with h|h
      · exact List.mem_cons_of_mem _ (ih X h x b)
      obtain ⟨Y,m,rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp b with rfl|k
      · simp
      · exact List.mem_cons_of_mem _ (ih Y m x k)
  unfold changed
  rw [Nat.pow_add,← size U,← size T,Nat.mul_comm 2, Nat.mul_assoc]
  generalize subsets U = xs at *
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have e : right G x = right H x := by
      funext r; apply propext
      have a := sub x (by simp)
      exact ⟨fun h y m => (same y (a y m) r).mp (h y m),
        fun h y m => (same y (a y m) r).mpr (h y m)⟩
    have u := bucket_loss G H x T e
    have v := complement_sum G H x (subsets T)
    rw [Nat.mul_comm 2] at v
    have k := ih fun X m => sub X (List.mem_cons_of_mem _ m)
    rw [total,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

#print axioms budget
end BicliqueBudget
