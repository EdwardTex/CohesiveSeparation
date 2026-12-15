import DirectedFreeze
open Layers Flat DirectedFreeze
namespace ArcLift
open scoped Classical
variable {V : Type} {G X Y : Rel V} {A B T W : List V} {f : V → Fin 5}

def tour (x y : Fin 5) : Bool := decide ((y.val+5-x.val)%5 = 1 ∨ (y.val+5-x.val)%5 = 2)
def five : List (Fin 5) := [0,1,2,3,4]

theorem orient : ∀ x y : Fin 5, x ≠ y → tour x y = !(tour y x) := by decide
theorem missing : ∀ x : Fin 5, five.countP (fun z => !(tour x z)) = 3 ∧
    five.countP (fun z => !(tour z x)) = 3 := by decide

structure Host (G : Rel V) (A B T W : List V) (f : V → Fin 5) : Prop where
  h : Blocks G A B T
  a : A.length = 3
  b : B.length = 3
  inj : ∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y
  palette : (W.map f).Sublist five
  full : ∀ x ∈ W, ∀ y, x ≠ y → G x y = true
  simple : ∀ x, G x x = false
  cut : ∃ E, All A B T = E ++ W ∧ ∀ x ∈ E, x ∉ W

noncomputable def liftD (G : Rel V) (W : List V) (f : V → Fin 5) (X : Rel V) : Rel V :=
  fun x y => if x ∈ W ∧ y ∈ W then tour (f x) (f y) || X x y else G x y

noncomputable def joinG (G : Rel V) (W : List V) (X : Rel V) : Rel V :=
  fun x y => if x ∈ W ∧ y ∈ W then X x y else G x y
def reciprocal (D : Rel V) : Rel V := fun x y => D x y && D y x

theorem splitCount (L : List V) (p : V → Bool) :
    L.countP p + L.countP (fun z => !(p z)) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons,List.length_cons]
    cases p a <;> simp <;> omega

theorem localDegree (h : Host G A B T W f) (p : V → Bool) (q : Fin 5 → Bool)
    (m : five.countP (fun z => !(q z)) = 3)
    (ext : ∀ z, z ∉ W → p z = true)
    (inc : ∀ z ∈ W, q (f z) = true → p z = true) :
    B.length + T.length ≤ (All A B T).countP p := by
  obtain ⟨E,e,dis⟩ := h.cut
  have bound : W.countP (fun z => !(q (f z))) ≤ 3 := by
    rw [← m]; have t := h.palette.countP_le (p:=fun z => !(q z))
    rw [List.countP_map] at t; exact t
  have inc' : W.countP (fun z => q (f z)) ≤ W.countP p := by
    have e : W.countP (fun z => q (f z)) = W.countP (fun z => q (f z) && p z) := by
      apply List.countP_congr
      intro z hz
      have := inc z hz
      cases e : q (f z) <;> simp_all only [Bool.false_and,Bool.true_and,forall_const,eq_self_iff_true]
    rw [e]; exact countMono _ (fun _ u => (Bool.and_eq_true_iff.mp u).2)
  have l := congrArg List.length e
  simp only [All,List.length_append] at l
  have u := splitCount W (fun z => q (f z))
  rw [e,List.countP_append,List.countP_eq_length.mpr (fun z hz => ext z (dis z hz))]
  have := h.a
  omega

theorem dense (h : Host G A B T W f) (X : Rel V) :
    Dense (All A B T) (liftD G W f X) (B.length+T.length) := by
  intro x
  by_cases u : x ∈ W
  · have e : ∀ z, z ∉ W → G x z = true := fun z hz => h.full x u z (by rintro rfl; contradiction)
    constructor
    · exact localDegree h _ (tour (f x)) (missing _).1
        (fun z a => by simp [liftD,a,e z a])
        (fun z a p => by simp [liftD,u,a,p])
    · exact localDegree h _ (fun z => tour z (f x)) (missing _).2
        (fun z a => by simp [liftD,a,h.h.sym z x,e z a])
        (fun z a p => by simp [liftD,u,a,p])
  · have out : liftD G W f X x = G x := by funext y; simp [liftD,u]
    have inn : (fun z => liftD G W f X z x) = G x := by funext z; simp [liftD,u,h.h.sym z x]
    rw [out,inn]; exact ⟨(degree h.h x).1,(degree h.h x).1⟩

theorem subgraph (h : Host G A B T W f) (ir : ∀ x, X x x = false) :
    Sub (liftD G W f X) G := by
  intro x y p
  by_cases m : x ∈ W ∧ y ∈ W
  · apply h.full x m.1
    rintro rfl
    simp [liftD,m.1,ir,tour] at p; omega
  · simpa [liftD,m] using p

theorem readout (h : Host G A B T W f) (s : Sym X) :
    reciprocal (liftD G W f X) = joinG G W X := by
  funext x y
  by_cases a : x ∈ W <;> by_cases b : y ∈ W
  · by_cases e : f x = f y
    · simp [reciprocal,liftD,joinG,a,b,e,s y x,tour]; omega
    simp only [reciprocal,liftD,joinG,a,b,true_and,if_true,s y x,orient _ _ e]
    cases tour (f y) (f x) <;> cases X x y <;> rfl
  all_goals simp [reciprocal,liftD,joinG,a,b,h.h.sym y x]

theorem labels (h : Host G A B T W f) (ir : ∀ x, X x x = false)
    (a b c d : Nat) (x y : V) :
    (DMember (All A B T) (liftD G W f X) a b x ↔ max a b ≤ 3+T.length) ∧
    (InSome (dir (All A B T) c d) (liftD G W f X) x y ↔
      liftD G W f X x y = true ∧ max c d ≤ T.length) := by
  rw [directedCore h.h (subgraph h ir) (dense h X),
      directedTruss h.h (subgraph h ir) (h.a.trans h.b.symm) (dense h X),h.b]
  simp

theorem oneArc (h : Host G A B T W f) (sx : Sym X) (sy : Sym Y)
    {x y : V} (a : x ∈ W) (b : y ∈ W) (ne : x ≠ y)
    (old : X x y = false) (new : Y x y = true) :
    (liftD G W f X x y = false ∧ liftD G W f X y x = true ∨
     liftD G W f X y x = false ∧ liftD G W f X x y = true) ∧
     liftD G W f Y x y = true ∧ liftD G W f Y y x = true := by
  have e : f x ≠ f y := fun eq => ne (h.inj x a y b eq)
  simp only [liftD,a,b,true_and,if_true,sx y x,sy y x,old,new,orient _ _ e]
  cases tour (f y) (f x) <;> simp

theorem unchanged (G : Rel V) (W : List V) (f : V → Fin 5) (x y : V)
    (same : x ∈ W → y ∈ W → X x y = Y x y) :
    liftD G W f X x y = liftD G W f Y x y := by
  by_cases e : x ∈ W ∧ y ∈ W
  · simp [liftD,same e.1 e.2]
  simp [liftD,e]

#print axioms labels
#print axioms readout
#print axioms oneArc
end ArcLift
