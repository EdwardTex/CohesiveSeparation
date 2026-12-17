import RankCharge
import EditPacking

/- Removing one exterior point from a minimal set of blockers restores
   few points on average. The larger projection is a direct change. -/
namespace OverlapCharge
open DeltaFamily RankJoin RankCharge NetDelta LinkWalk EditPacking
open Classical
noncomputable section
variable {V : Type} {P Q : Family V} {A X : SetOf V}
  {D L E : List V} {r h : Nat}

def affected (f : V → List V) (E : List V) (j : V) :=
  pick E (fun x => j ∈ f x)

def load (f : V → List V) (E : List V) : List V → Nat
  | [] => 0
  | j::t => (affected f E j).length + load f E t

theorem sumRows (f : V → List V) (x : V) (E L : List V) :
    load f (x::E) L = (pick L (fun j => j ∈ f x)).length + load f E L := by
  induction L with
  | nil => rfl
  | cons j t ih =>
    simp only [load,ih]
    by_cases w : j ∈ f x <;> simp [affected,pick,w] <;> omega

theorem light (f : V → List V) (nd : L.Nodup) (bound : ∀ x, (f x).length ≤ r)
    (many : E.length * r < L.length * (h+1)) :
    ∃ j ∈ L, (affected f E j).length ≤ h := by
  have total : load f E L ≤ E.length * r := by
    clear many
    induction E with
    | nil =>
      suffices u : ∀ T : List V, load f [] T = 0 by simp [u]
      intro T
      induction T with
      | nil => rfl
      | cons x t ih => simp [load,affected,pick,ih]
    | cons x t ih =>
      have k : (pick L (fun j => j ∈ f x)).length ≤ r :=
        Nat.le_trans (size (distinct nd) (fun _ u => (picked.mp u).2)) (bound x)
      rw [sumRows,List.length_cons,Nat.succ_mul]
      omega
  apply Classical.byContradiction
  intro n
  suffices w : ∀ T : List V, (∀ j ∈ T, h < (affected f E j).length) →
      T.length * (h+1) ≤ load f E T by
    have := w L (fun j hj => Nat.lt_of_not_le fun z => n ⟨j,hj,z⟩)
    omega
  intro T
  induction T with
  | nil => simp [load]
  | cons j t ih =>
    intro a
    have := ih fun z hz => a z (by simp [hz])
    have k := a j (by simp)
    rw [load,List.length_cons,Nat.succ_mul]
    omega

theorem blockers (q : hereditary Q) (w : rank Q (r+1)) (m : shore Q A (pts L) X) :
    ∃ f : V → List V, (∀ x, (f x).length ≤ r) ∧
      ∀ x, A x → ¬X x → ∀ j, Q (union (put X x) (pts (L.erase j))) → j ∈ f x := by
  have ex (x : V) : ∃ R : List V, R.length ≤ r ∧
      (A x → ¬X x → ∀ j, Q (union (put X x) (pts (L.erase j))) → j ∈ R) := by
    by_cases h : A x ∧ ¬X x
    case neg => exact ⟨[],Nat.zero_le _,fun a b => (h ⟨a,b⟩).elim⟩
    have n : ¬Q (union (pts L) (put X x)) := by
      rw [swap]
      intro e
      have s : sub (put X x) A := fun z u =>
        u.elim (m.1.2 z) (fun t => t.symm ▸ h.1)
      exact h.2 (m.2 _ ⟨e,s⟩ (fun _ a => .inl a) x (.inr rfl))
    obtain ⟨R,b,s,u⟩ := shrink q w (q _ _ (fun _ a => .inr a) m.1.1) n
    refine ⟨R,b,fun _ _ j t => ?_⟩
    apply Classical.byContradiction
    intro miss
    apply u
    rw [swap]
    exact q _ _ (fun z hz => hz.imp_right fun a =>
      (List.mem_erase_of_ne (show z ≠ j from fun e => miss (e ▸ a))).mpr (s z a)) t
  exact ⟨fun x => Classical.choose (ex x), fun x => (Classical.choose_spec (ex x)).1,
    fun x => (Classical.choose_spec (ex x)).2⟩

theorem nearby (p : hereditary P) (q : hereditary Q) (w : rank Q (r+1))
    (all : ∀ v, v ∈ D) (m : inside P A X) (t : shore Q A (pts L) X)
    (nd : L.Nodup) (irred : ∀ j ∈ L, ¬shore Q A (pts (L.erase j)) X)
    (s : ∀ x, A x → ¬X x → x ∈ E) (many : E.length * r < L.length * (h+1)) :
    ∃ U, direct Q P U ∧ inside P (meet U A) X ∧ misses (meet U A) X h := by
  obtain ⟨f,b,g⟩ := blockers q w t
  obtain ⟨j,hj,k⟩ := light f nd b many
  obtain ⟨Y,u,v⟩ := RankJoin.extend q all
    (q _ _ (fun _ z => z.imp_right fun l => List.mem_of_mem_erase l) t.1.1) m.1.2
    (J:=pts (L.erase j))
  obtain ⟨U,i,e⟩ := RankJoin.lift q all u
  have z : ¬P U := by
    intro a
    have c : P Y := p _ _ (fun _ l => (show meet U A _ from e ▸ l).1) a
    have eq := antisym v (m.2 _ ⟨c,u.1.2⟩ v)
    exact irred j hj (eq.symm ▸ u)
  refine ⟨U,⟨i,z⟩,?_,?_⟩ <;> rw [←e]
  · exact ⟨⟨m.1.1,v⟩,fun Z a l => m.2 Z ⟨a.1,comp a.2 u.1.2⟩ l⟩
  refine ⟨_,k,fun x hx n => picked.mpr ⟨s x (u.1.2 x hx) n,?_⟩⟩
  apply g x (u.1.2 x hx) n j
  exact q _ _ (fun z a => a.imp_left fun b => b.elim (v z) (fun eq => eq.symm ▸ hx)) u.1.1

/-- For any X whose chosen full completion is common, either a small
    external set makes X maximal on A or one opposite direct change
    contains X with only h extra points on A. -/
theorem account (p : hereditary P) (q : hereditary Q) (w : rank Q (r+1))
    (all : ∀ v, v ∈ D) (nd : D.Nodup) (m : inside P A X)
    (t : maximal Q (PrefixEnum.greedy P D X))
    (s : ∀ x, A x → ¬X x → x ∈ E) (h : Nat) :
    (∃ U, direct Q P U ∧ inside P (meet U A) X ∧ misses (meet U A) X h) ∨
    ∃ L : List V, L.length * (h+1) ≤ E.length * r ∧ shore Q A (pts L) X := by
  obtain ⟨u,b⟩ := NetDelta.complete p all m.1.1
  have e := NetRoute.recover p m u.1 b
  let U := PrefixEnum.greedy P D X
  let L := D.filter (fun x => decide (U x ∧ ¬A x))
  have l : ∀ x, pts L x ↔ U x ∧ ¬A x := by simp [pts,L,all]
  have a : sub U (union X (pts L)) := by
    intro x i
    by_cases j : A x
    · exact .inl (e.symm ▸ (show meet U A x from ⟨i,j⟩))
    exact .inr ((l x).mpr ⟨i,j⟩)
  have y : shore Q A (pts L) X := by
    refine ⟨⟨q _ _ (fun x z => z.elim (b x) (fun h => ((l x).mp h).1)) t.1,m.1.2⟩,?_⟩
    intro Y v g x i
    have j := t.2 _ v.1 (comp a (fun z f => f.imp_left (g z))) x (.inl i)
    exact e.symm ▸ (show meet U A x from ⟨j,v.2 x i⟩)
  have small : ∃ M : List V, M.Nodup ∧ shore Q A (pts M) X ∧
      ∀ j ∈ M, ¬shore Q A (pts (M.erase j)) X := by
    suffices aux : ∀ n, ∀ Z : List V, Z.length ≤ n → Z.Nodup → shore Q A (pts Z) X →
        ∃ M : List V, M.Nodup ∧ shore Q A (pts M) X ∧
          ∀ j ∈ M, ¬shore Q A (pts (M.erase j)) X from
      aux _ L (Nat.le_refl _) (List.filter_sublist.nodup nd) y
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Z z d v
      by_cases drop : ∃ j ∈ Z, shore Q A (pts (Z.erase j)) X
      · obtain ⟨j,i,g⟩ := drop
        have k := List.length_pos_of_mem i
        have c := List.length_erase_of_mem i
        exact ih (Z.erase j).length (by omega) _ (Nat.le_refl _) (d.erase j) g
      exact ⟨Z,d,v,fun j hj f => drop ⟨j,hj,f⟩⟩
  obtain ⟨M,d,v,f⟩ := small
  by_cases a : M.length * (h+1) ≤ E.length * r
  · exact .inr ⟨M,a,v⟩
  exact .inl (nearby p q w all m v d f s (Nat.lt_of_not_le a))

theorem listBound (p : hereditary P) (w : rank P r) (pos : 0 < r) (h : Nat)
    (A : SetOf V) :
    ∃ F : List (SetOf V), F.length ≤ r^h ∧
      ∀ X, inside P A X → misses A X h → X ∈ F := by
  induction h generalizing A with
  | zero =>
    refine ⟨[A],by simp,?_⟩
    rintro X t ⟨E,b,s⟩
    have e : E = [] := List.eq_nil_of_length_eq_zero (by omega)
    have i : sub A X := fun x a => Classical.byContradiction fun n => by
      have := s x a n
      simp [e] at this
    simp [antisym t.1.2 i]
  | succ m ih =>
    by_cases f : P A
    · refine ⟨[A],by simpa using (Nat.pow_pos pos : 0 < r^(m+1)),fun X t _ => ?_⟩
      simp [antisym t.1.2 (t.2 _ ⟨f,reflSub _⟩ t.1.2)]
    obtain ⟨M,c,s,n⟩ := w A f
    let G := fun x => Classical.choose (ih (drop A x))
    refine ⟨M.flatMap G,?_ ,?_⟩
    · have b : ∀ x ∈ M, (G x).length ≤ r^m :=
        fun x _ => (Classical.choose_spec (ih (drop A x))).1
      apply Nat.le_trans (NetRoute.flat b)
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_right _ c
    rintro X t ⟨E,u,v⟩
    have z : ∃ x ∈ M, ¬X x := by
      apply Classical.byContradiction
      intro no
      exact n (p _ _ (fun x i => Classical.byContradiction fun k => no ⟨x,i,k⟩) t.1.1)
    obtain ⟨x,i,b⟩ := z
    have g := v x (s x i) b
    apply List.mem_flatMap.mpr
    refine ⟨x,i,(Classical.choose_spec (ih (drop A x))).2 X ?_ ⟨E.erase x,?_,?_⟩⟩
    · exact ⟨⟨t.1.1,fun y l => ⟨t.1.2 y l,fun e => b (e ▸ l)⟩⟩,
        fun U k => t.2 U ⟨k.1,fun _ l => (k.2 _ l).1⟩⟩
    · rw [List.length_erase_of_mem g]
      omega
    exact fun y l k => (List.mem_erase_of_ne l.2).mpr (v y l.1 k)
end
end OverlapCharge
