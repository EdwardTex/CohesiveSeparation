import DoubleBirth
open Layers Flat CoreTruss
namespace DoubleBirth
open Part
variable {m : Nat} {a b : Node m}
theorem affine (f : Nat → Nat) (step : ∀ n, f (n+1) + f 0 = f n + f 1)
    (m : Nat) :
    (f 0 + 1 ≤ f 1 → m + f 0 ≤ f m) ∧
    (f 1 ≤ f 0 + 1 → f m ≤ m + f 0) := by
  induction m with
  | zero => simp
  | succ m ih => have := step m; omega

theorem good (k d : Nat) (h : (k=0 ∧ d=3) ∨ (k=1 ∧ d=2) ∨ (k=7 ∧ d=3)) :
    Sub (graph (m:=m) k) (und (vertices m) (m+d) (graph k)) := by
  intro a b e
  have t := table a.1 b.1
  simp only [Bool.and_eq_true] at t
  have p : enough k d a.1 b.1 = true := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t.1.1.1
    · exact t.1.1.2
    exact t.1.2
  simp [enough,(Bool.and_eq_true_iff.mp e).1] at p
  have s := (affine (fun n => support n k a.1 b.1) (fun _ => incr _ _) m).1 p.2
  have := measure k _ _ e
  exact Bool.and_eq_true_iff.mpr ⟨e,decide_eq_true (by omega)⟩

theorem deficient (e : graph (code a.1 b.1) a b = true) (l : code a.1 b.1 < 7) :
    (vertices m).countP (U (graph (code a.1 b.1)) a b) < m+3 := by
  have t := (Bool.and_eq_true_iff.mp (table a.1 b.1)).2
  have g := (Bool.and_eq_true_iff.mp e).1
  unfold adj at g
  simp only [early,decide_eq_true_eq] at t
  have p := (t.resolve_left (of_decide_eq_true g).1).resolve_left (by omega)
  have s := (affine (fun n => support n (code a.1 b.1) a.1 b.1) (fun _ => incr _ _) m).2 p.2
  have := measure _ _ _ e
  omega

theorem prune (J : Rel (Node m)) (sub : Sub J (graph 1))
    (ok : Sub J (und (vertices m) (m+3) J)) :
    ∀ k, k ≤ 7 → Sub J (graph k) := by
  intro k
  induction k with
  | zero =>
    intro _ i j e
    exact ((edit m).2.2 i j).mpr (.inl (sub _ _ e))
  | succ k ih =>
    intro l i j e
    have o := sub _ _ e
    have g := of_decide_eq_true (Bool.and_eq_true_iff.mp o).1
    have t : code i.1 j.1 ≠ 0 ∧ (1=0 ∨ 1 ≤ code i.1 j.1 ∧ code i.1 j.1 ≤ 7) := g
    have prev := ih (by omega)
    have h := prev i j e
    have u : code i.1 j.1 ≠ 0 ∧ (k=0 ∨ k ≤ code i.1 j.1 ∧ code i.1 j.1 ≤ 7) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    by_cases eq : code i.1 j.1 = k
    · have p := of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono _ _ _ _ prev _ _ (ok _ _ e))).2
      subst k
      have w := deficient h (by omega); omega
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨t.1,.inr ⟨by omega,by omega⟩⟩,
      (Bool.and_eq_true_iff.mp h).2⟩

theorem moved (e : graph 1 a b = true) :
    InUnd (vertices m) (m+3) (graph 0) a b ∧
    (¬InUnd (vertices m) (m+3) (graph 1) a b ↔ code a.1 b.1 < 7) := by
  have h := ((edit m).2.2 a b).mpr (.inl e)
  refine ⟨⟨_,sym 0,fun _ _ q => q,good 0 3 (by simp),h⟩,?_,?_⟩
  · intro no
    apply Classical.byContradiction; intro g
    apply no
    have sub : Sub (graph (m:=m) 7) (graph 1) := by
      intro i j t; simp [graph,adj] at t ⊢; grind
    refine ⟨_,sym 7,sub,good 7 3 (by simp),?_⟩
    simp [graph,adj] at e ⊢; grind
  · rintro l ⟨J,_,sub,ok,j⟩
    have h := prune J sub ok 7 (by decide) _ _ j
    simp [graph,adj] at h; omega

theorem ceiling (m : Nat) :
    (vertices m).countP (U (graph 0) (rep m x) (rep m q)) = m+3 := by
  have e := ((edit m).2.2 _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have t := measure _ _ _ e
  have h := affine (fun n => support n 0 x q) (fun _ => incr _ _) m
  have l := h.1 (by decide +kernel)
  have u := h.2 (by decide +kernel)
  change _ + diag 0 x + diag 0 q = support m 0 x q at t
  rw [show diag 0 x = 0 by rfl,show diag 0 q = 0 by rfl] at t
  rw [show support 0 0 x q = 3 by decide +kernel] at l u; omega

theorem exactMove (e : graph 1 a b = true) :
    (∃ t, ¬InUnd (vertices m) t (graph 1) a b ∧ InUnd (vertices m) t (graph 0) a b)
    ↔ code a.1 b.1 < 7 := by
  refine ⟨?_,fun h => ⟨_,(moved e).2.mpr h,(moved e).1⟩⟩
  rintro ⟨t,no,J,s,h,p,j⟩
  have l : m+3 ≤ t := by
    by_cases w : t ≤ m+2
    · apply False.elim; apply no
      refine ⟨_,sym 1,fun _ _ q => q,?_,e⟩
      intro i j a
      have q := of_decide_eq_true (Bool.and_eq_true_iff.mp (good 1 2 (m:=m) (by simp) i j a)).2
      exact Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true (Nat.le_trans w q)⟩
    omega
  have d : J (rep m x) (rep m q) = true := by
    apply Classical.byContradiction; intro bad
    apply no; refine ⟨J,s,?_,p,j⟩
    intro i j t
    rcases ((edit m).2.2 i j).mp (h _ _ t) with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r
    · contradiction
    exact (bad ((s _ _).trans t)).elim
  have u := of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono _ _ _ _ h _ _ (p _ _ d))).2
  rw [ceiling] at u
  have eq : t=m+3 := by omega
  subst t; exact (moved e).2.mp no
#print axioms exactMove
end DoubleBirth
