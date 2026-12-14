import Minima
open Layers Flat
namespace CoreTruss
theorem memFin {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]
theorem ndMap {V W : Type} {D : List V} (nd : D.Nodup)
    (f : V → W) (inj : ∀ x y, f x = f y → x = y) : (D.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {x y} ne e => ne (inj x y e)) nd
theorem ndFin (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    exact ⟨by simp; intro x _ e; have := congrArg Fin.val e; simp at this,ndMap ih _ (by simp)⟩

abbrev V (m : Nat) := Bool × Fin (m+1)
def vs (m : Nat) : List (V m) :=
  (List.finRange (m+1)).map (Prod.mk false) ++ (List.finRange (m+1)).map (Prod.mk true)
variable {m : Nat}
theorem enum (m : Nat) :
    (vs m).Nodup ∧ (∀ x, x ∈ vs m) ∧ (vs m).length = 2*(m+1) := by
  refine ⟨?_,?_,by simp [vs]; omega⟩
  · rw [vs,List.Nodup,List.pairwise_append]
    refine ⟨ndMap (ndFin _) _ (by simp),ndMap (ndFin _) _ (by simp),?_⟩
    simp
  · rintro ⟨b,i⟩; cases b <;> simp [vs,memFin]

def net (s : Bool) (x y : V m) := (x.1 != y.1) && (s || x.2 != 0 || y.2 != 0)
theorem sym (s : Bool) : Sym (@net m s) := by
  intro x y; simp [net,bne_comm,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
def Single {T : Type} (G H : Rel T) (x y : T) :=
  x ≠ y ∧ G x y = false ∧ ∀ u v, H u v = true ↔
    G u v = true ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x)
theorem single (m : Nat) :
    Single (@net m false) (net true) (false,0) (true,0) := by
  refine ⟨by simp,by simp [net],?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;> by_cases a : x=0 <;> by_cases b : y=0 <;> simp [net,a,b]

theorem opposite (s : Bool) (x : V m) (X : V m → Bool) :
    (vs m).countP (fun y => net s x y && X y) =
    (List.finRange (m+1)).countP (fun i => net s x (!x.1,i) && X (!x.1,i)) := by
  rcases x with ⟨b,i⟩
  cases b <;> simp [vs,List.countP_append,List.countP_map,Function.comp_def,net]

theorem jump (x : V m) :
    ¬Member (vs m) (net false) (m+1) x ∧ Member (vs m) (net true) (m+1) x := by
  constructor
  · rintro ⟨X,e,h⟩
    have step (y : V m) (hy : X y = true) (i : Fin (m+1)) :
        net false y (!y.1,i) = true ∧ X (!y.1,i) = true := by
      have w := of_decide_eq_true (Bool.and_eq_true_iff.mp (h y hy)).2
      rw [opposite] at w
      have w := Nat.le_trans (Nat.le_of_eq (List.length_finRange (n:=m+1))) w
      exact Bool.and_eq_true_iff.mp (List.countP_eq_length.mp
        (Nat.le_antisymm List.countP_le_length w) i (memFin _))
    have w := (step _ (step _ e 0).2 0).1
    simp [net] at w
  · refine ⟨fun _ => true,rfl,fun y _ => Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ?_⟩⟩
    rw [opposite]
    simp [net]
theorem noTriangle (s : Bool) (x y : V m) (e : net s x y = true) (t : Nat) :
    InUnd (vs m) t (net s) x y ↔ t=0 := by
  constructor
  · intro h
    obtain ⟨H,_,sub,ok,a⟩ := h
    have c := of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono _ _ _ _ sub x y (ok x y a))).2
    have zero : (vs m).countP (U (net s) x y) = 0 := by
      apply List.countP_eq_zero.mpr
      intro z _
      cases i : x.1 <;> cases j : y.1 <;> cases k : z.1 <;> simp [U,net,i,j,k] at e ⊢
    omega
  · rintro rfl
    exact ⟨_,sym s,fun _ _ a => a,fun _ _ a => by simp [und,a],e⟩

abbrev W (m : Nat) := Sum (V m) (V m)
def host (s : Bool) : Rel (W m)
  | .inl _, .inl _ => false
  | .inr x, .inr y => net s x y
  | _, _ => true
def whole (m : Nat) : List (W m) := (vs m).map Sum.inl ++ (vs m).map Sum.inr
theorem symH (s : Bool) : Sym (@host m s) := by
  rintro (x|x) (y|y) <;> first | rfl | exact sym _ _ _
theorem enumH (m : Nat) :
    (whole m).Nodup ∧ (∀ x, x ∈ whole m) ∧ (whole m).length = 4*(m+1) := by
  refine ⟨?_,?_,by simp [whole,(enum m).2.2]; omega⟩
  · rw [whole,List.Nodup,List.pairwise_append]
    refine ⟨ndMap (enum m).1 _ (by simp),ndMap (enum m).1 _ (by simp),?_⟩
    intro a u b v eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    contradiction
  · rintro (x|x) <;> simp [whole,(enum m).2.1]

theorem singleH (m : Nat) :
    Single (@host m false) (host true) (.inr (false,0)) (.inr (true,0)) := by
  refine ⟨by simp, (single m).2.1,?_⟩
  rintro (x|x) (y|y) <;> simp [host]
  exact (single m).2.2 x y

theorem sameCore (s : Bool) (x : W m) (k : Nat) :
    Member (whole m) (host s) k x ↔ k ≤ 2*(m+1) := by
  constructor
  · rintro ⟨X,u,h⟩
    have pick : ∃ z, X z = true ∧ ∀ y, (host s z (.inl y) && X (.inl y)) = false := by
      by_cases a : ∃ i, X (.inl i) = true
      · obtain ⟨i,p⟩ := a; exact ⟨.inl i,p,by simp [host]⟩
      exact ⟨x,u,fun y => by simp [show X (.inl y) = false by
        cases j : X (.inl y); rfl; exact (a ⟨y,j⟩).elim]⟩
    obtain ⟨z,p,r⟩ := pick
    have a := of_decide_eq_true (Bool.and_eq_true_iff.mp (h z p)).2
    simp [whole,List.countP_append,List.countP_map,Function.comp_def,r] at a
    exact Nat.le_trans a ((enum m).2.2 ▸ List.countP_le_length)
  · intro le
    refine ⟨fun _ => true,rfl,fun y _ => ?_⟩
    cases y <;> simp [core,whole,List.countP_append,List.countP_map,Function.comp_def,host,(enum m).2.2] <;> omega

theorem allTruss : ∀ x y : W m, host true x y = true →
    InUnd (whole m) (m+1) (host true) x y := by
  apply (Minima.trussFloor (symH _) _ _).mp
  rintro (x|x) (y|y) e
  · contradiction
  · simp [whole,U,host,List.countP_append,List.countP_map,Function.comp_def]
    have a := (jump y).2
    rcases y with ⟨b,i⟩; cases b <;> simp [vs,net,List.countP_append,List.countP_map,Function.comp_def]
  · simp [whole,U,host,List.countP_append,List.countP_map,Function.comp_def]
    rcases x with ⟨b,i⟩; cases b <;> simp [vs,net,List.countP_append,List.countP_map,Function.comp_def]
  · simp [whole,U,host,List.countP_append,List.countP_map,Function.comp_def,(enum m).2.2]; omega

theorem noneTruss (x y : W m) :
    ¬InUnd (whole m) (m+1) (host false) x y := by
  rintro ⟨H,sy,sub,ok,h⟩
  have empty (z : V m) (v : V m) : H (.inl z) (.inr v) ≠ true := by
    intro hv
    let X := fun i => H (.inl z) (.inr i)
    apply (jump v).1
    refine ⟨X,hv,fun i hi => Bool.and_eq_true_iff.mpr ⟨hi,decide_eq_true ?_⟩⟩
    have t := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok _ _ hi)).2
    have q (w : V m) : H (.inl z) (.inl w) = false := by
      cases a : H (.inl z) (.inl w)
      · rfl
      · exact (Bool.false_ne_true (sub _ _ a)).elim
    change m+1 ≤ (whole m).countP (U H (.inl z) (.inr i)) at t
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
      obtain ⟨z,_,p⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) w)
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
      cases z with
      | inl l => exact empty _ _ ((sy _ _).trans a)
      | inr l =>
        have e := sub _ _ h
        have f := sub _ _ a
        have g := sub _ _ b
        cases u : i.1 <;> cases v : j.1 <;> cases w : l.1 <;> simp [host,net,u,v,w] at e f g

theorem coreOnly (m : Nat) :
    (vs m).Nodup ∧ (∀ x, x ∈ vs m) ∧ (vs m).length = 2*(m+1) ∧
    (∀ s, Sym (@net m s) ∧ ∀ x : V m, net s x x = false) ∧
    Single (@net m false) (net true) (false,0) (true,0) ∧
    (∀ x, ¬Member (vs m) (net false) (m+1) x ∧ Member (vs m) (net true) (m+1) x) ∧
    (∀ x y, net false x y = true → ∀ t, InUnd (vs m) t (net false) x y ↔
      InUnd (vs m) t (net true) x y) := by
  refine ⟨(enum m).1,(enum m).2.1,(enum m).2.2,fun s => ⟨sym s,by simp [net]⟩,single m,jump,?_⟩
  intro x y e t
  rw [noTriangle _ _ _ e,noTriangle _ _ _ (((single m).2.2 x y).mpr (.inl e))]

theorem trussOnly (m : Nat) :
    (whole m).Nodup ∧ (∀ x, x ∈ whole m) ∧ (whole m).length = 4*(m+1) ∧
    (∀ s, Sym (@host m s) ∧ ∀ x : W m, host s x x = false) ∧
    Single (@host m false) (host true) (.inr (false,0)) (.inr (true,0)) ∧
    (∀ x k, Member (whole m) (host false) k x ↔ Member (whole m) (host true) k x) ∧
    (∀ x y, host false x y = true → ¬InUnd (whole m) (m+1) (host false) x y ∧
      InUnd (whole m) (m+1) (host true) x y) := by
  refine ⟨(enumH m).1,(enumH m).2.1,(enumH m).2.2,fun s => ⟨symH s,?_⟩,singleH m,?_,?_⟩
  · rintro (x|x) <;> simp [host,net]
  · intro x k; rw [sameCore,sameCore]
  · intro x y e
    exact ⟨noneTruss _ _,allTruss _ _ (((singleH m).2.2 x y).mpr (.inl e))⟩
#print axioms coreOnly
#print axioms trussOnly
end CoreTruss
