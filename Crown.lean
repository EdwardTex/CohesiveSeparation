import BiFreeze
namespace Crown
open BiFreeze BicliqueBudget
open scoped Classical
variable {L : Type}

structure Perm (L : Type) where
  p : L → L
  q : L → L
  pq : ∀ x, p (q x) = x
  qp : ∀ x, q (p x) = x

def idPerm (L : Type) : Perm L := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def graph (w : Perm L) : Graph L L := fun x y => x ≠ w.p y

theorem missing (w : Perm L) (X : List L) (y : L) :
    right (graph w) X y ↔ w.p y ∉ X := by
  exact ⟨fun r m => r _ m rfl, fun n x m e => n (e ▸ m)⟩

theorem closed (w : Perm L) (X : List L) : Closed (graph w) X := by
  intro x h
  apply Classical.byContradiction
  intro m
  exact h (w.q x) ((missing w X _).mpr (by rwa [w.pq])) (w.pq x).symm

theorem eqRight (w : Perm L) (X : List L) :
    right (graph (idPerm L)) X = right (graph w) X ↔
    ∀ x, x ∈ X ↔ w.p x ∈ X := by
  constructor
  · intro e x
    have z := congrFun e x
    have k := (missing (idPerm L) X x).symm.trans ((iff_of_eq z).trans (missing w X x))
    simpa [idPerm] using not_congr k
  · intro h
    funext y
    apply propext
    rw [missing,missing]
    exact not_congr (h y)

def Cycle (w : Perm L) (T : List L) : Prop :=
  (∀ x, x ∉ T → w.p x = x) ∧
  (∀ x ∈ T, w.p x ∈ T) ∧
  (∀ x ∈ T, w.p x ≠ x) ∧
  (∀ P : L → Prop, (∀ x ∈ T, P x ↔ P (w.p x)) → ∀ x ∈ T, ∀ y ∈ T, P x → P y)

theorem fullSub {Y T : List L} (m : Y.Sublist T) (n : T.Nodup) (all : T ⊆ Y) : Y = T := by
  induction m with
  | slnil => rfl
  | @cons l r x m ih =>
    have a : x ∈ l := all (by simp)
    exact ((List.nodup_cons.mp n).1 (m.subset a)).elim
  | @cons₂ l r x m ih =>
    have k := List.nodup_cons.mp n
    exact congrArg _ (ih k.2 (fun {y} u => (List.mem_cons.mp
      (all (List.mem_cons_of_mem _ u))).resolve_left (by rintro rfl; exact k.1 u)))

theorem rigid {w : Perm L} {T X Y : List L} (n : T.Nodup) (cy : Cycle w T)
    (dis : ∀ y ∈ T, y ∉ X) (s : Y ∈ subsets T) :
    right (graph (idPerm L)) (Y++X) = right (graph w) (Y++X) ↔ Y=[] ∨ Y=T := by
  rw [eqRight]
  constructor
  · intro h
    by_cases u : ∃ x, x ∈ Y
    · obtain ⟨x,m⟩ := u
      right
      apply fullSub (sub s) n
      intro y hy
      have z := cy.2.2.2 (fun z => z ∈ Y++X) (fun z _ => h z)
        x ((sub s).subset m) y hy (List.mem_append_left _ m)
      exact (List.mem_append.mp z).resolve_right (dis y hy)
    left
    cases Y with
    | nil => rfl
    | cons x l => exact (u ⟨x,by simp⟩).elim
  · intro k x
    by_cases a : x ∈ T
    · have b := cy.2.1 x a
      rcases k with rfl|rfl
      · simp [dis x a,dis _ b]
      · simp [a,b]
    · rw [cy.1 x a]

theorem totalApp {α : Type} (f : α → Nat) (a b : List α) :
    total f (a++b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons x xs h => simp [total,h,Nat.add_assoc]
theorem totalMap {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp [total,h]

theorem totalEq {α : Type} {f g : α → Nat} {xs : List α}
    (p : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    rw [total,total,p x (by simp),h (fun y m => p y (List.mem_cons_of_mem _ m))]

theorem zero {α : Type} (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [total]

theorem emptySum (T : List L) :
    total (fun Y => if Y=[] then 2 else 0) (subsets T) = 2 := by
  induction T with
  | nil => simp [subsets,total]
  | cons x xs ih =>
    rw [subsets,totalApp,totalMap,ih]
    simp [zero]

theorem fullSum (T : List L) :
    total (fun Y => if Y=T then 2 else 0) (subsets T) = 2 := by
  induction T with
  | nil => simp [subsets,total]
  | cons x xs ih =>
    rw [subsets,totalApp,totalMap]
    have z : total (fun Y => if Y=x::xs then 2 else 0) (subsets xs) = 0 := by
      rw [← zero (subsets xs)]
      apply totalEq
      intro Y m
      have v := (sub m).length_le
      have ne : Y ≠ x::xs := by intro e; rw [e,List.length_cons] at v; omega
      simp [ne,zero]
    simp [z,ih]

theorem totalAdd {α : Type} (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,total,total,ih]; omega

theorem exactChange {w : Perm L} {U T : List L} (n : T.Nodup) (cy : Cycle w T)
    (dis : ∀ y ∈ T, y ∉ U) (len : 2 ≤ T.length) :
    changed (graph (idPerm L)) (graph w) U T + 2^U.length*4 =
       2*2^(U.length+T.length) := by
  have b (X : List L) (m : X ∈ subsets U) :
      total (fun Y => loss (graph (idPerm L)) (graph w) (Y++X)) (subsets T) = 4 := by
    let f := fun Y : List L => if Y=[] then 2 else 0
    let g := fun Y : List L => if Y=T then 2 else 0
    have e : 4 = total (fun Y => f Y + g Y) (subsets T) := by
      rw [totalAdd]; unfold f g; rw [emptySum,fullSum]
    rw [e]
    apply totalEq
    intro Y s
    have r := rigid n cy (fun y hy h => dis y hy ((sub m).subset h)) s
    have ne : T ≠ [] := by rintro rfl; simp at len
    simp only [loss,closed,if_true,true_and,r,f,g]
    by_cases k : Y=[]
    · subst Y; simp [Ne.symm ne]
    by_cases j : Y=T <;> simp [k,j,ne]
  unfold changed
  rw [Nat.pow_add,← size U,← size T,Nat.mul_comm 2,Nat.mul_assoc]
  generalize subsets U = xs at b ⊢
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have e := b x (by simp)
    have p := complement_sum (graph (idPerm L)) (graph w) x (subsets T)
    rw [Nat.mul_comm 2] at p
    have i := ih fun X m => b X (List.mem_cons_of_mem _ m)
    rw [total,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega
#print axioms exactChange
end Crown

namespace Crown
open BiFreeze BicliqueBudget
open scoped Classical
variable {L : Type}
theorem except (D : List L) (nd : D.Nodup) (x : L) (m : x ∈ D) :
    card D (fun z => z ≠ x) = D.length-1 := by
  unfold card
  rw [(List.perm_cons_erase m).countP_eq,List.countP_cons,if_neg (by simp),
    Nat.add_zero,←List.length_erase_of_mem m]
  apply List.countP_eq_length.mpr
  intro z hz
  simp only [decide_eq_true_eq]; exact fun e => nd.not_mem_erase (e ▸ hz)

theorem pq (w : Perm L) (x y : L) : graph w x y ↔ y ≠ w.q x := by
  constructor
  · rintro a rfl; exact a (w.pq _).symm
  · intro a h
    apply a
    rw [h,w.qp]

theorem row (D : List L) (nd : D.Nodup) (all : ∀ x, x ∈ D) (w : Perm L) (x : L) :
    card D (graph w x) = D.length-1 := by
  have q : graph w x = fun y => y ≠ w.q x := funext fun y => propext (pq w x y)
  rw [q,except D nd _ (all _)]

theorem col (D : List L) (nd : D.Nodup) (all : ∀ x, x ∈ D) (w : Perm L) (x : L) :
    card D (BiFreeze.flip (graph w) x) = D.length-1 := except D nd _ (all _)

theorem regular {G : Graph L L} {D : List L} {d a b : Nat}
    (l : ∀ x, card D (G x) = d) (r : ∀ y, card D (BiFreeze.flip G y) = d)
    (pa : 0 < a) (x : L) :
    Left D D G a b x ↔ a ≤ d ∧ b ≤ d := by
  constructor
  · rintro ⟨X,Y,⟨p,q⟩,h⟩
    have v := p x h
    have pos := Nat.lt_of_lt_of_le pa v
    obtain ⟨y,_,hy⟩ := List.countP_pos_iff.mp pos
    have e : Y y ∧ G x y := by simpa using hy
    exact ⟨Nat.le_trans (Nat.le_trans v (mono (Q:=G x) fun _ _ i => i.2)) (Nat.le_of_eq (l x)),
      Nat.le_trans (Nat.le_trans (q _ e.1) (mono (Q:=BiFreeze.flip G y) fun _ _ i => i.2)) (Nat.le_of_eq (r y))⟩
  · rintro ⟨u,v⟩
    refine ⟨fun _ => True,fun _ => True,⟨?_,?_⟩,trivial⟩
    · intro z _
      exact Nat.le_trans (Nat.le_trans u (Nat.le_of_eq (l z).symm)) (mono (fun _ _ m => ⟨trivial,m⟩))
    · intro z _
      exact Nat.le_trans (Nat.le_trans v (Nat.le_of_eq (r z).symm)) (mono (fun _ _ m => ⟨trivial,m⟩))

theorem frozenCore (D : List L) (nd : D.Nodup) (all : ∀ x, x ∈ D) (v w : Perm L) :
    Frozen D D (graph v) (graph w) := by
  intro a b pa pb
  constructor
  · intro x
    exact (regular (row D nd all v) (col D nd all v) pa x).trans
      (regular (row D nd all w) (col D nd all w) pa x).symm
  · intro y
    exact (regular (col D nd all v) (row D nd all v) pb y).trans
      (regular (col D nd all w) (row D nd all w) pb y).symm

-- A butterfly at xy is specified by the opposite vertex pair z,t.
noncomputable def butterflies (D : List L) (G : Graph L L) (x y : L) :=
  total (fun z => if z ≠ x ∧ G z y then
    card D (fun t => t ≠ y ∧ G x t ∧ G z t) else 0) D

def BMember (D : List L) (G : Graph L L) (t : Nat) (x y : L) : Prop :=
  ∃ A : Graph L L, A x y ∧ (∀ i j, A i j → G i j) ∧
    ∀ i j, A i j → t ≤ butterflies D A i j

theorem totalMono {f g : L → Nat} (p : ∀ x, f x ≤ g x) (D : List L) :
    total f D ≤ total g D := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (p x) ih

theorem bfMono {A G : Graph L L} (s : ∀ i j, A i j → G i j) (D : List L) (x y : L) :
    butterflies D A x y ≤ butterflies D G x y := by
  apply totalMono
  intro z
  split
  · rename_i h
    rw [if_pos ⟨h.1,s _ _ h.2⟩]
    exact mono fun _ _ m => ⟨m.1,s _ _ m.2.1,s _ _ m.2.2⟩
  · exact Nat.zero_le _

theorem removeOne (D : List L) (nd : D.Nodup) {x : L} (m : x ∈ D)
    (P : L → Prop) :
    card D (fun z => z ≠ x ∧ P z) = card (D.erase x) P := by
  unfold card
  rw [(List.perm_cons_erase m).countP_eq,List.countP_cons,if_neg (by simp),Nat.add_zero]
  apply List.countP_congr
  intro z hz
  have n : z ≠ x := fun e => nd.not_mem_erase (e ▸ hz)
  simp [n]

theorem totalCard (D : List L) (P : L → Prop) (k : Nat) :
    total (fun z => if P z then k else 0) D = card D P * k := by
  unfold card
  induction D with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,List.countP_cons,ih,Nat.add_mul]
    by_cases p : P x <;> simp [p,Nat.add_comm]

theorem support (D : List L) (nd : D.Nodup) (all : ∀ x, x ∈ D) (w : Perm L)
    {x y : L} (e : graph w x y) :
    butterflies D (graph w) x y = (D.length-2)*(D.length-3) := by
  let P := fun z => z ≠ x ∧ graph w z y
  have ct : card D P = D.length-2 := by
    unfold P graph
    have m := (List.mem_erase_of_ne (Ne.symm e)).mpr (all _)
    rw [removeOne D nd (all x),except _ (nd.erase _) _ m,List.length_erase_of_mem (all x)]
    omega
  rw [← ct,← totalCard]
  apply totalEq
  intro z _
  by_cases p : z ≠ x ∧ graph w z y
  · rw [if_pos p,if_pos (show P z from p)]
    have h : (fun t => t ≠ y ∧ graph w x t ∧ graph w z t) =
        (fun t => t ≠ y ∧ t ≠ w.q x ∧ t ≠ w.q z) := by
      funext t; simp only [pq]
    have m := (List.mem_erase_of_ne (Ne.symm ((pq _ _ _).mp e))).mpr (all _)
    have n := (List.mem_erase_of_ne (Ne.symm ((pq _ _ _).mp p.2))).mpr (all _)
    have f : w.q z ≠ w.q x := by
      intro eq
      have a := congrArg w.p eq
      rw [w.pq,w.pq] at a
      exact p.1 a
    have j := (List.mem_erase_of_ne f).mpr n
    rw [h,removeOne D nd (all _),removeOne _ (nd.erase _) m,
        except _ ((nd.erase _).erase _) _ j,List.length_erase_of_mem m,
        List.length_erase_of_mem (all y)]
    omega
  · rw [if_neg p,if_neg (show ¬P z from p)]

theorem bitruss (D : List L) (nd : D.Nodup) (all : ∀ x, x ∈ D) (w : Perm L)
    (t : Nat) (x y : L) : BMember D (graph w) t x y ↔
      graph w x y ∧ t ≤ (D.length-2)*(D.length-3) := by
  constructor
  · rintro ⟨A,e,s,k⟩
    exact ⟨s _ _ e,Nat.le_trans (k _ _ e) (Nat.le_trans (bfMono s D x y) (Nat.le_of_eq (support D nd all w (s _ _ e))))⟩
  · rintro ⟨e,k⟩
    exact ⟨_,e,fun _ _ h => h,fun _ _ h => Nat.le_trans k (Nat.le_of_eq (support D nd all w h).symm)⟩

#print axioms frozenCore
#print axioms bitruss
end Crown
