import Std

namespace Cohesive
abbrev C := Fin 7
def colors : List C := [0,1,2,3,4,5,6]
def arc (i j : C) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  d == 1 || d == 2 || d == 4

def cyc (i j l : C) := arc j l && arc l i
def flow (i j l : C) :=
  (arc l i && arc l j) || (arc i l && arc l j) || (arc i l && arc j l)

theorem tournament : ∀ i j : C, i ≠ j → arc i j = true ∨ arc j i = true := by decide
theorem template : ∀ i j, arc i j = true →
    arc j i = false ∧ colors.countP (cyc i j) = 2 ∧
    colors.countP (flow i j) = 3 := by decide
theorem partition : ∀ i j l, arc i j = true →
    ¬ (cyc i j l = true ∧ flow i j l = true) := by decide

def total (w : C → Nat) := (colors.map w).sum
def masked (p : C → Bool) (w : C → Nat) (l : C) := if p l then w l else 0

theorem add (u v : C → Nat) :
    total (fun i => u i + v i) = total u + total v := by
  simp [total,colors]; omega

theorem mono {u v : C → Nat} (h : ∀ i, u i ≤ v i) : total u ≤ total v := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6
  simp [total,colors]; omega

theorem constTotal (k : Nat) : total (fun _ => k) = 7*k := by
  simp [total,colors]; omega

theorem maskedConst (p : C → Bool) (k : Nat) :
    total (masked p (fun _ => k)) = colors.countP p * k := by
  unfold total
  generalize colors = L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,Nat.add_mul]
    cases h : p i <;> simp [masked,h,Nat.add_comm]

def pin (i : C) (n : Nat) := masked (fun l => decide (l = i)) (fun _ => n)
theorem pinSum (i : C) (n : Nat) : total (pin i n) = n := by
  change total (masked (fun l => decide (l = i)) (fun _ => n)) = n
  have h : ∀ j : C, colors.countP (fun l => decide (l = j)) = 1 := by decide
  rw [maskedConst, h, Nat.one_mul]

theorem squeeze (w : C → Nat) (i j : C) (hij : i ≠ j)
    (hi : w i = 0) (hj : w j = 0) (k : Nat) (lower : 5*k ≤ total w)
    (bound : ∀ l, w l ≤ k) (l : C) (li : l ≠ i) (lj : l ≠ j) : w l = k := by
  have H : total (fun r => w r + (pin i k r + (pin j k r + pin l (k-w l) r))) ≤
      total (fun _ => k) := by
    apply mono
    intro r
    have := bound r
    simp only [pin,masked,decide_eq_true_eq]
    split <;> split <;> split <;> simp_all <;> omega
  rw [add,add,add,pinSum,pinSum,pinSum,constTotal] at H
  have := bound l
  omega

theorem budget (w m : C → Nat) (i j : C) (hij : i ≠ j)
    (hi : w i = 0) (hj : w j = 0) (h : ∀ l, w l ≤ m l) :
    total w + (m i + m j) ≤ total m := by
  have H : total (fun r => w r + (pin i (m i) r + pin j (m j) r)) ≤ total m := by
    apply mono
    intro r
    by_cases a : r = i
    · subst r; simp [pin,masked,hij,hi]
    by_cases b : r = j
    · subst r; simp [pin,masked,Ne.symm hij,hj]
    simpa [pin,masked,a,b] using h r
  rwa [add,add,pinSum,pinSum] at H

variable {V : Type}
abbrev Layers (V : Type) := C → List V
abbrev Link (V : Type) := C → V → C → V → Bool
def size (S : Layers V) (i : C) := (S i).length
def common (S : Layers V) (A : Link V) (i : C) (x : V) (j : C) (y : V) (r : C) :=
  (S r).countP (fun z => A i x r z && A j y r z)
def Edge (S : Layers V) (A : Link V) (i : C) (x : V) (j : C) (y : V) :=
  x ∈ S i ∧ y ∈ S j ∧ A i x j y = true

-- In the oriented host, each unordered link follows arc i j.
-- A common neighbor's color determines its unique triangle type.
structure Valid (S : Layers V) (A : Link V) (k b : Nat) : Prop where
  distinct : ∀ i, (S i).Nodup
  sym : ∀ i x j y, A i x j y = A j y i x
  independent : ∀ i x y, A i x i y = false
  limit : total (size S) ≤ b
  nonempty : ∃ i x j y, Edge S A i x j y
  active : ∀ i x, x ∈ S i → ∃ j y, Edge S A i x j y
  support : ∀ i x j y, Edge S A i x j y → arc i j = true →
    2*k ≤ total (masked (cyc i j) (common S A i x j y)) ∧
    3*k ≤ total (masked (flow i j) (common S A i x j y))

abbrev Small (S : Layers V) (A : Link V) (k : Nat) := Valid S A k (7*k)
variable {S : Layers V} {A : Link V} {k b : Nat} {i j : C} {x y : V}

theorem diff (h : Valid S A k b) (e : Edge S A i x j y) : i ≠ j := by
  intro eq; subst j
  have := e.2.2
  rw [h.independent] at this
  contradiction

theorem basic (h : Valid S A k b) (i j : C) (x y : V) :
    common S A i x j y i = 0 ∧ common S A i x j y j = 0 ∧
    ∀ l, common S A i x j y l ≤ size S l := by
  refine ⟨?_,?_,fun _ => List.countP_le_length⟩ <;>
    apply List.countP_eq_zero.mpr <;> simp [h.independent]

theorem lowerDir (h : Valid S A k b) (e : Edge S A i x j y) (a : arc i j = true) :
    5*k ≤ total (common S A i x j y) := by
  obtain ⟨u,v⟩ := h.support _ _ _ _ e a
  have H := Nat.add_le_add u v
  rw [← add] at H
  refine Nat.le_trans (by omega : 5*k ≤ 2*k + 3*k) (Nat.le_trans H (mono ?_))
  intro l
  have := partition i j l a
  simp only [masked]
  split <;> split <;> simp_all

theorem lower (h : Valid S A k b) (e : Edge S A i x j y) :
    5*k ≤ total (common S A i x j y) := by
  rcases tournament i j (diff h e) with a|a
  · exact lowerDir h e a
  · have b : Edge S A j y i x := ⟨e.2.1,e.1,(h.sym j y i x).trans e.2.2⟩
    have eq : common S A i x j y = common S A j y i x := by
      funext l
      simp [common,Bool.and_comm]
    rw [eq]; exact lowerDir h b a

theorem pairBound (h : Small S A k) (e : Edge S A i x j y) :
    size S i + size S j ≤ 2*k := by
  obtain ⟨a,b,c⟩ := basic h i j x y
  have := budget _ _ i j (diff h e) a b c
  have := lower h e
  have := h.limit
  omega

theorem cap (h : Small S A k) (i : C) : size S i ≤ k := by
  by_cases big : size S i ≤ k
  · exact big
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (S i)
    (List.ne_nil_of_length_pos (show 0 < size S i by omega))
  obtain ⟨j,y,e⟩ := h.active i x hx
  obtain ⟨a,b,c⟩ := basic h i j x y
  let d := 2*k - size S i
  have localCap : ∀ l, common S A i x j y l ≤ d := by
    intro l
    by_cases pos : 0 < common S A i x j y l
    · obtain ⟨z,hz,hz'⟩ := List.countP_pos_iff.mp pos
      have := pairBound h (show Edge S A i x l z from
        ⟨hx,hz,(Bool.and_eq_true_iff.mp hz').1⟩)
      have := c l
      unfold d; omega
    omega
  have B := budget _ (fun _ => d) i j (diff h e) a b localCap
  rw [constTotal] at B
  have := lower h e
  have := pairBound h e
  dsimp [d] at B
  omega

theorem saturated (h : Small S A k) (e : Edge S A i x j y)
    (l : C) (li : l ≠ i) (lj : l ≠ j) :
    size S l = k ∧ ∀ z ∈ S l, A i x l z = true ∧ A j y l z = true := by
  obtain ⟨a,b,c⟩ := basic h i j x y
  have H := squeeze _ i j (diff h e) a b k (lower h e)
    (fun r => Nat.le_trans (c r) (cap h r)) l li lj
  have hm := cap h l
  have hl := c l
  have eq : size S l = k := by omega
  refine ⟨eq,fun z hz => Bool.and_eq_true_iff.mp ?_⟩
  exact List.countP_eq_length.mp (H.trans eq.symm) z hz

theorem third (i j : C) : ∃ l : C, l ≠ i ∧ l ≠ j := by
  have h : ∀ a b : C, (0 ≠ a ∧ 0 ≠ b) ∨ (1 ≠ a ∧ 1 ≠ b) ∨ (2 ≠ a ∧ 2 ≠ b) := by decide
  rcases h i j with u|u|u
  · exact ⟨0,u⟩
  · exact ⟨1,u⟩
  · exact ⟨2,u⟩

theorem fullSize (h : Small S A k) (hk : 0 < k) (r : C) : size S r = k := by
  obtain ⟨i,x,j,y,e⟩ := h.nonempty
  obtain ⟨l,li,lj⟩ := third i j
  obtain ⟨hl,hs⟩ := saturated h e l li lj
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil (S l)
    (List.ne_nil_of_length_pos (show 0 < size S l by omega))
  have ne := diff h e
  by_cases ri : r = i
  · subst r
    exact (saturated h (show Edge S A j y l z from ⟨e.2.1,hz,(hs z hz).2⟩)
      i ne (Ne.symm li)).1
  by_cases rj : r = j
  · subst r
    exact (saturated h (show Edge S A i x l z from ⟨e.1,hz,(hs z hz).1⟩)
      j ri (Ne.symm lj)).1
  exact (saturated h e r ri rj).1

theorem complete (h : Small S A k) (hk : 0 < k) (hx : x ∈ S i)
    (hy : y ∈ S j) (ne : i ≠ j) : A i x j y = true := by
  obtain ⟨r,z,e⟩ := h.active i x hx
  by_cases jr : j = r
  · subst r
    obtain ⟨l,li,lj⟩ := third i j
    have hs := saturated h e l li lj
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil (S l)
      (List.ne_nil_of_length_pos (show 0 < size S l by rw [hs.1]; exact hk))
    have b : Edge S A i x l u := ⟨hx,hu,(hs.2 u hu).1⟩
    exact ((saturated h b j (Ne.symm ne) (Ne.symm lj)).2 y hy).1
  exact ((saturated h e j (Ne.symm ne) jr).2 y hy).1

theorem endpoints : ∀ i j l, arc i j = true →
    (cyc i j l = true ∨ flow i j l = true) → l ≠ i ∧ l ≠ j := by decide

theorem build (hk : 0 < k) (nd : ∀ i, (S i).Nodup)
    (hs : ∀ i, size S i = k) (sym : ∀ i x j y, A i x j y = A j y i x)
    (ind : ∀ i x y, A i x i y = false)
    (all : ∀ i x j y, x ∈ S i → y ∈ S j → i ≠ j → A i x j y = true) :
    Small S A k := by
  have occ : ∀ i, ∃ x, x ∈ S i := by
    intro i
    exact List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (show 0 < size S i by rw [hs]; exact hk))
  have act : ∀ i x, x ∈ S i → ∃ j y, Edge S A i x j y := by
    intro i x hx
    obtain ⟨j,hj,_⟩ := third i i
    obtain ⟨y,hy⟩ := occ j
    exact ⟨j,y,hx,hy,all i x j y hx hy (Ne.symm hj)⟩
  refine ⟨nd,sym,ind,?_,?_,act,?_⟩
  · rw [show size S = fun _ => k from funext hs,constTotal]; exact Nat.le_refl _
  · obtain ⟨x,hx⟩ := occ 0
    exact ⟨0,x,act 0 x hx⟩
  · intro i x j y e a
    have calcMask (p : C → Bool) (hp : ∀ l, p l = true →
        cyc i j l = true ∨ flow i j l = true) :
        total (masked p (common S A i x j y)) = colors.countP p * k := by
      rw [← maskedConst]
      apply congrArg total
      funext l
      unfold masked
      split
      · next hl =>
          obtain ⟨li,lj⟩ := endpoints i j l a (hp l hl)
          exact Eq.trans (List.countP_eq_length.mpr (fun z hz =>
            Bool.and_eq_true_iff.mpr ⟨all i x l z e.1 hz (Ne.symm li),
              all j y l z e.2.1 hz (Ne.symm lj)⟩)) (hs l)
      · rfl
    rw [calcMask _ (fun _ h => Or.inl h),calcMask _ (fun _ h => Or.inr h),
      (template i j a).2.1,(template i j a).2.2]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

-- V labels each shore independently. Use Fin n after padding the smaller shore.
def Balanced (B : V → V → Bool) (k : Nat) :=
  ∃ X Y : List V, X.Nodup ∧ Y.Nodup ∧ X.length = k ∧ Y.length = k ∧
    ∀ x ∈ X, ∀ y ∈ Y, B x y = true

def host (B : V → V → Bool) : Link V := fun i x j y =>
  if i = j then false else if i = 0 ∧ j = 1 then B x y
  else if j = 0 ∧ i = 1 then B y x else true

theorem hostSym (B : V → V → Bool) (i : C) (x : V) (j : C) (y : V) :
    host B i x j y = host B j y i x := by
  unfold host
  have aux : ∀ a b : C, ∀ s t : Bool,
      (if a = b then false else if a = 0 ∧ b = 1 then s else if b = 0 ∧ a = 1 then t else true) =
      (if b = a then false else if b = 0 ∧ a = 1 then t else if a = 0 ∧ b = 1 then s else true) := by decide
  exact aux i j (B x y) (B y x)

def Target (B : V → V → Bool) (k : Nat) := ∃ S, Small S (host B) k

theorem reduction (B : V → V → Bool) (hk : 0 < k) : Balanced B k ↔ Target B k := by
  constructor
  · rintro ⟨X,Y,nx,ny,lx,ly,b⟩
    let T : Layers V := fun i => if i = 1 then Y else X
    refine ⟨T,build hk ?_ ?_ (hostSym B) (by simp [host]) ?_⟩
    · intro i; unfold T; split <;> assumption
    · intro i; unfold size T; split <;> assumption
    · intro i x j y hx hy ne
      simp only [host,if_neg ne]
      split
      · next h =>
          rcases h with ⟨rfl,rfl⟩
          exact b x (by simpa [T] using hx) y (by simpa [T] using hy)
      · split
        · next h =>
            rcases h with ⟨rfl,rfl⟩
            exact b y (by simpa [T] using hy) x (by simpa [T] using hx)
        · rfl
  · rintro ⟨T,h⟩
    refine ⟨T 0,T 1,h.distinct 0,h.distinct 1,fullSize h hk 0,fullSize h hk 1,?_⟩
    intro x hx y hy
    simpa [host] using complete h hk hx hy (by decide : (0:C) ≠ 1)

#print axioms reduction
end Cohesive
