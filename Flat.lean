import Simulations
open Layers
namespace Flat
variable {V : Type}

-- A and B list two independent sets. T is the variable graph.
-- Tail rows have at most |B| nonneighbours, including the vertex itself.
structure Blocks (G : Rel V) (A B T : List V) : Prop where
  sym : Sym G
  cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ T
  aa : ∀ x ∈ A, ∀ y ∈ A, G x y = false
  bb : ∀ x ∈ B, ∀ y ∈ B, G x y = false
  ab : ∀ x ∈ A, ∀ y ∈ B, G x y = true
  atail : ∀ x ∈ A, ∀ y ∈ T, G x y = true
  btail : ∀ x ∈ B, ∀ y ∈ T, G x y = true
  order : B.length ≤ A.length
  tail : ∀ x ∈ T, T.length ≤ B.length + T.countP (G x)

variable {G H : Rel V} {A B T : List V}
def All (A B T : List V) := A ++ B ++ T
def Member (L : List V) (G : Rel V) (k : Nat) (x : V) : Prop :=
  ∃ X, X x = true ∧ ∀ y, X y = true → core L G k X y = true

theorem degree (h : Blocks G A B T) (x : V) :
    B.length + T.length ≤ (All A B T).countP (G x) ∧
    (x ∉ A → A.length + T.length ≤ (All A B T).countP (G x)) := by
  simp only [All,List.countP_append]
  rcases h.cover x with a|b|t
  · rw [List.countP_eq_length.mpr (h.ab x a),List.countP_eq_length.mpr (h.atail x a)]
    exact ⟨by omega,fun n => (n a).elim⟩
  · have eq : A.countP (G x) = A.length := List.countP_eq_length.mpr
      (fun y m => (h.sym _ _).trans (h.ab y m x b))
    rw [eq,List.countP_eq_length.mpr (h.btail x b)]
    have := h.order; omega
  · have eq : A.countP (G x) = A.length := List.countP_eq_length.mpr
      (fun y m => (h.sym _ _).trans (h.atail y m x t))
    have eq' : B.countP (G x) = B.length := List.countP_eq_length.mpr
      (fun y m => (h.sym _ _).trans (h.btail y m x t))
    rw [eq,eq']
    have := h.order; have := h.tail x t; omega

theorem coreFlat (h : Blocks G A B T) (k : Nat) (x : V) :
    Member (All A B T) G k x ↔ k ≤ B.length + T.length := by
  constructor
  · rintro ⟨X,m,ok⟩
    have w : ∃ y, X y = true ∧ A.countP (fun z => G y z && X z) = 0 := by
      by_cases e : ∃ y ∈ A, X y = true
      · obtain ⟨y,a,p⟩ := e
        exact ⟨y,p,List.countP_eq_zero.mpr fun z hz => by simp [h.aa y a z hz]⟩
      exact ⟨x,m,List.countP_eq_zero.mpr fun z hz f => e ⟨z,hz,(Bool.and_eq_true_iff.mp f).2⟩⟩
    obtain ⟨y,p,a⟩ := w
    have u := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok y p)).2
    simp only [All,List.countP_append,a] at u
    have b := List.countP_le_length (l:=B) (p:=fun z => G y z && X z)
    have c := List.countP_le_length (l:=T) (p:=fun z => G y z && X z)
    omega
  · intro le
    refine ⟨fun _ => true,rfl,fun y _ => ?_⟩
    simpa [core] using Nat.le_trans le (degree h y).1

theorem inter (p q : V → Bool) (L : List V) :
    L.countP p + L.countP q ≤ L.length + L.countP (fun z => p z && q z) := by
  induction L with
  | nil => simp
  | cons z l ih =>
    simp only [List.countP_cons,List.length_cons]
    cases a : p z <;> cases b : q z <;> simp <;> omega

theorem support (h : Blocks G A B T) {x y : V} (e : G x y = true) :
    T.length ≤ (All A B T).countP (U G x y) := by
  have w := inter (G x) (G y) (All A B T)
  change (All A B T).countP (G x) + (All A B T).countP (G y) ≤
    (All A B T).length + (All A B T).countP (U G x y) at w
  have len : (All A B T).length = A.length+B.length+T.length := by simp [All,Nat.add_assoc]
  obtain ⟨p,q⟩ := degree h x
  obtain ⟨r,s⟩ := degree h y
  by_cases a : x ∈ A
  · have ny : y ∉ A := fun b => by have := h.aa x a y b; simp_all
    have := s ny; omega
  · have := q a; omega

theorem trussFlat (h : Blocks G A B T) (t : Nat) (x y : V) :
    InUnd (All A B T) t G x y ↔ G x y = true ∧ t ≤ T.length := by
  constructor
  · rintro ⟨H,sy,sub,ok,e⟩
    refine ⟨sub x y e,?_⟩
    apply Classical.byContradiction
    intro large
    have extra : ∀ u v, H u v = true → ∃ z ∈ A ++ B, H u z = true ∧ H v z = true := by
      intro u v m
      have w := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok u v m)).2
      rw [All,List.countP_append] at w
      have := List.countP_le_length (l:=T) (p:=U H u v)
      have pos : 0 < (A++B).countP (U H u v) := by omega
      obtain ⟨z,r,s⟩ := List.countP_pos_iff.mp pos
      exact ⟨z,r,Bool.and_eq_true_iff.mp s⟩
    have noAB : ∀ a ∈ A, ∀ b ∈ B, H a b ≠ true := by
      intro a ha b hb m
      obtain ⟨z,hz,i,j⟩ := extra a b m
      rcases List.mem_append.mp hz with u|u
      · have := sub _ _ i; rw [h.aa a ha z u] at this; contradiction
      · have := sub _ _ j; rw [h.bb b hb z u] at this; contradiction
    obtain ⟨z,hz,i,_⟩ := extra x y e
    obtain ⟨w,hw,_,j⟩ := extra x z i
    rcases List.mem_append.mp hz with a|a <;> rcases List.mem_append.mp hw with b|b
    · have := sub _ _ j; rw [h.aa z a w b] at this; contradiction
    · exact noAB z a w b j
    · exact noAB w b z a ((sy w z).trans j)
    · have := sub _ _ j; rw [h.bb z a w b] at this; contradiction
  · rintro ⟨e,le⟩
    exact ⟨G,h.sym,fun _ _ m => m,fun _ _ m =>
      Bool.and_eq_true_iff.mpr ⟨m,decide_eq_true (Nat.le_trans le (support h m))⟩,e⟩

#print axioms coreFlat
#print axioms trussFlat
end Flat

namespace Flat
open Layers
variable {V : Type} {G H : Rel V} {A B T : List V}

def IsClique (G : Rel V) (S : V → Prop) : Prop :=
  ∀ x, S x → ∀ y, S y → x ≠ y → G x y = true
def MaxOn (G : Rel V) (D : List V) (S : V → Prop) : Prop :=
  IsClique G S ∧ (∀ x, S x → x ∈ D) ∧
    ∀ x ∈ D, (∀ y, S y → x ≠ y → G x y = true) → S x
def extend (a b : V) (S : V → Prop) (x : V) := x = a ∨ x = b ∨ S x

theorem disjA (h : Blocks G A B T) {x : V} (a : x ∈ A) (t : x ∈ T) : False := by
  have := h.aa x a x a
  rw [h.atail x a x t] at this; contradiction
theorem disjB (h : Blocks G A B T) {x : V} (b : x ∈ B) (t : x ∈ T) : False := by
  have := h.bb x b x b
  rw [h.btail x b x t] at this; contradiction
theorem disjAB (h : Blocks G A B T) {x : V} (a : x ∈ A) (b : x ∈ B) : False := by
  have := h.aa x a x a
  rw [h.ab x a x b] at this; contradiction

theorem cliqueProduct (h : Blocks G A B T) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (S : V → Prop) (st : ∀ x, S x → x ∈ T) :
    MaxOn G (All A B T) (extend a b S) ↔ MaxOn G T S := by
  constructor
  · rintro ⟨c,_,m⟩
    refine ⟨fun x u y v => c x (.inr (.inr u)) y (.inr (.inr v)),st,?_⟩
    intro x xt adj
    have w : extend a b S x := by
      apply m x (List.mem_append_right _ xt)
      rintro y (rfl|rfl|p) ne
      · exact (h.sym _ _).trans (h.atail _ ha _ xt)
      · exact (h.sym _ _).trans (h.btail _ hb _ xt)
      · exact adj y p ne
    rcases w with rfl|rfl|p
    · exact (disjA h ha xt).elim
    · exact (disjB h hb xt).elim
    · exact p
  · rintro ⟨c,_,m⟩
    refine ⟨?_,?_,?_⟩
    · rintro x (rfl|rfl|u) y (rfl|rfl|v) ne
      · contradiction
      · exact h.ab _ ha _ hb
      · exact h.atail _ ha _ (st _ v)
      · exact (h.sym _ _).trans (h.ab _ ha _ hb)
      · contradiction
      · exact h.btail _ hb _ (st _ v)
      · exact (h.sym _ _).trans (h.atail _ ha _ (st _ u))
      · exact (h.sym _ _).trans (h.btail _ hb _ (st _ u))
      · exact c x u y v ne
    · intro x _
      simp only [All,List.mem_append,or_assoc]
      exact h.cover x
    · intro x _ adj
      rcases h.cover x with i|i|i
      · left; apply Classical.byContradiction; intro ne
        have := adj a (.inl rfl) ne
        rw [h.aa _ i _ ha] at this; contradiction
      · right; left; apply Classical.byContradiction; intro ne
        have := adj b (.inr (.inl rfl)) ne
        rw [h.bb _ i _ hb] at this; contradiction
      exact .inr (.inr (m x i (fun y u => adj y (.inr (.inr u)))))

theorem exhaust (h : Blocks G A B T) {a₀ b₀ : V} (ha : a₀ ∈ A) (hb : b₀ ∈ B)
    {S : V → Prop} (m : MaxOn G (All A B T) S) :
    ∃ a ∈ A, ∃ b ∈ B, S = extend a b (fun x => S x ∧ x ∈ T) := by
  have la : ∃ a ∈ A, S a := by
    apply Classical.byContradiction
    intro bad
    refine bad ⟨a₀,ha,m.2.2 a₀ (by simp [All,ha]) ?_⟩
    intro y sy _
    rcases h.cover y with t|t|t
    · exact (bad ⟨y,t,sy⟩).elim
    · exact h.ab _ ha _ t
    · exact h.atail _ ha _ t
  have lb : ∃ b ∈ B, S b := by
    apply Classical.byContradiction
    intro bad
    refine bad ⟨b₀,hb,m.2.2 b₀ (by simp [All,hb]) ?_⟩
    intro y sy _
    rcases h.cover y with t|t|t
    · exact (h.sym _ _).trans (h.ab _ t _ hb)
    · exact (bad ⟨y,t,sy⟩).elim
    · exact h.btail _ hb _ t
  obtain ⟨a,xa,sa⟩ := la
  obtain ⟨b,xb,sb⟩ := lb
  refine ⟨a,xa,b,xb,?_⟩
  funext x; apply propext
  constructor
  · intro sx
    rcases h.cover x with i|i|i
    · left; apply Classical.byContradiction; intro ne
      have := m.1 x sx a sa ne
      rw [h.aa _ i _ xa] at this; contradiction
    · right; left; apply Classical.byContradiction; intro ne
      have := m.1 x sx b sb ne
      rw [h.bb _ i _ xb] at this; contradiction
    exact .inr (.inr ⟨sx,i⟩)
  · rintro (rfl|rfl|v)
    · exact sa
    · exact sb
    · exact v.1

theorem simultaneous (g : Blocks G A B T) (h : Blocks H A B T)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (S : V → Prop) (st : ∀ x, S x → x ∈ T)
    (k t : Nat) (x y : V) (old : G x y = H x y) :
    (Member (All A B T) G k x ↔ Member (All A B T) H k x) ∧
    (InUnd (All A B T) t G x y ↔ InUnd (All A B T) t H x y) ∧
    ((¬(MaxOn G (All A B T) (extend a b S) ↔ MaxOn H (All A B T) (extend a b S))) ↔
      ¬(MaxOn G T S ↔ MaxOn H T S)) := by
  rw [coreFlat g,coreFlat h,trussFlat g,trussFlat h,old,
    cliqueProduct g ha hb S st,cliqueProduct h ha hb S st]
  simp
#print axioms exhaust
#print axioms simultaneous
end Flat
