import CoreTruss
open Layers Flat CoreTruss
namespace ExactChannels
variable {m : Nat}
def level (m : Nat) (s : Bool) := if s then m+1 else m
@[simp] theorem nz (i : Fin m) : i.succ ≠ 0 := by intro e; have := congrArg Fin.val e; simp at this
@[simp] theorem nzb (i : Fin m) : (i.succ != 0) = true := by simp
@[simp] theorem appSum (l r : List Nat) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem degree (s : Bool) (x : V m) :
    (vs m).countP (net s x) = if x.2=0 then level m s else m+1 := by
  rcases x with ⟨b,i⟩
  cases b <;> cases s <;> by_cases t : i=0 <;>
    simp [vs,List.countP_append,List.countP_map,Function.comp_def,net,t,level]
  all_goals first | simp [show (i != 0) = true by simpa using t] | (rw [List.finRange_succ]; simp [List.countP_map,Function.comp_def])

theorem coreExact (s : Bool) (x : V m) (k : Nat) :
    Member (vs m) (net s) k x ↔ k ≤ level m s := by
  constructor
  · rintro ⟨X,e,h⟩
    have t := of_decide_eq_true (Bool.and_eq_true_iff.mp (h x e)).2
    have u := Nat.le_trans t (countMono (vs m) (q:=net s x)
      (fun _ p => (Bool.and_eq_true_iff.mp p).1))
    rw [degree] at u
    cases s
    · change k ≤ m
      by_cases l : k ≤ m
      · exact l
      apply False.elim; apply (jump x).1
      refine ⟨X,e,fun y p => Bool.and_eq_true_iff.mpr ⟨p,decide_eq_true ?_⟩⟩
      exact Nat.le_trans (by omega : m+1 ≤ k) (of_decide_eq_true (Bool.and_eq_true_iff.mp (h y p)).2)
    simpa [level] using u
  intro h
  apply (Minima.coreFloor _ _ _).mp _ x
  intro i; rw [degree]; split
  · exact h
  cases s <;> simp [level] at h <;> omega

theorem trussExact (s : Bool) (x y : W m) (e : host s x y = true) (k : Nat) :
    InUnd (whole m) k (host s) x y ↔ k ≤ level m s := by
  constructor
  · by_cases le : k ≤ level m s
    · exact fun _ => le
    intro p; exfalso
    obtain ⟨H,sy,sub,ok,h⟩ := p
    have empty (z : V m) (v : V m) : H (.inl z) (.inr v) ≠ true := by
      intro hv
      let X := fun i => H (.inl z) (.inr i)
      apply le; apply (coreExact s v k).mp
      refine ⟨X,hv,fun i hi => Bool.and_eq_true_iff.mpr ⟨hi,decide_eq_true ?_⟩⟩
      have t := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok _ _ hi)).2
      have q (w : V m) : H (.inl z) (.inl w) = false := by
        cases a : H (.inl z) (.inl w)
        · rfl
        · exact (Bool.false_ne_true (sub _ _ a)).elim
      change k ≤ (whole m).countP (U H (.inl z) (.inr i)) at t
      simp [whole,List.countP_append,List.countP_map,Function.comp_def,U,q] at t
      apply Nat.le_trans t
      apply countMono
      intro w p
      have a := Bool.and_eq_true_iff.mp p
      exact Bool.and_eq_true_iff.mpr ⟨sub _ _ a.2,a.1⟩
    cases x with
    | inl i =>
      cases y with
      | inl j => exact Bool.false_ne_true (sub _ _ h)
      | inr j => exact empty _ _ h
    | inr i =>
      cases y with
      | inl j => exact empty _ _ ((sy _ _).trans h)
      | inr j =>
        have w := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok _ _ h)).2
        obtain ⟨z,_,p⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (by omega : 0 < k) w)
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
        cases z with
        | inl l => exact empty _ _ ((sy _ _).trans a)
        | inr l =>
          have e := sub _ _ h
          have f := sub _ _ a
          have g := sub _ _ b
          cases u : i.1 <;> cases v : j.1 <;> cases w : l.1 <;> simp [host,net,u,v,w] at e f g
  
  intro h
  apply (Minima.trussFloor (symH s) _ _).mp _ x y e
  rintro (u|u) (v|v) a
  · contradiction
  · simp [whole,U,host,List.countP_append,List.countP_map,Function.comp_def,degree]
    split <;> cases s <;> simp [level] at h ⊢ <;> omega
  · simp [whole,U,host,List.countP_append,List.countP_map,Function.comp_def,degree]
    split <;> cases s <;> simp [level] at h ⊢ <;> omega
  · simp [whole,U,host,List.countP_append,List.countP_map,Function.comp_def,(enum m).2.2]
    cases s <;> simp [level] at h <;> omega

def twiceEdges {T : Type} (D : List T) (G : Rel T) :=
  (D.map fun x => D.countP (G x)).sum

theorem netEdges (m : Nat) :
    twiceEdges (vs m) (net false) + 2 = 2*((m+1)*(m+1)) := by
  unfold twiceEdges
  simp only [degree]
  unfold vs
  simp [List.map_append,List.map_map,Function.comp_def,List.finRange_succ (n:=m),
    List.map_const',List.sum_replicate_nat,level]
  <;> simp [Nat.mul_add,Nat.add_mul] <;> omega

theorem plusSum {T : Type} (D : List T) (f : T → Nat) (a : Nat) :
    (D.map (fun x => a + f x)).sum = D.length*a + (D.map f).sum := by
  induction D with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul]; omega

theorem hostEdges (m : Nat) :
    twiceEdges (whole m) (host false) + 2 = 10*((m+1)*(m+1)) := by
  have h (x : V m) : (whole m).countP (host false (.inl x)) = (vs m).length := by
    simp [whole,List.countP_append,List.countP_map,Function.comp_def,host]
  have t (x : V m) : (whole m).countP (host false (.inr x)) =
      (vs m).length + (vs m).countP (net false x) := by
    simp [whole,List.countP_append,List.countP_map,Function.comp_def,host]
  have w := netEdges m
  unfold twiceEdges at *
  conv => lhs; lhs; arg 1; arg 2; unfold whole
  simp only [List.map_append,List.map_map,Function.comp_def,h,t,appSum,
    List.map_const',List.sum_replicate_nat]
  rw [plusSum (vs m) (fun x => (vs m).countP (net false x)),(enum m).2.2]
  rw [Nat.mul_mul_mul_comm 2 (m+1) 2 (m+1)]
  omega
#print axioms netEdges
#print axioms hostEdges
#print axioms coreExact
#print axioms trussExact
end ExactChannels
