import RankJoin

/- A local maximum on the opposite side either comes from an actual change,
   is an intersection of changed projections, or is already maximal with
   fewer than r exterior points. -/
namespace RankCharge
open DeltaFamily NetDelta RankJoin LinkWalk
variable {V : Type} {P Q : Family V} {A X J : SetOf V} {D L : List V} {r : Nat}

def coded (P Q : Family V) (A X : SetOf V) (r : Nat) :=
  ∃ G : Fin r → SetOf V, (∀ i, direct Q P (G i)) ∧
    X = fun x => ∀ i, meet (G i) A x

theorem compress (p : hereditary P) (q : hereditary Q) (w : rank Q (r+1))
    (all : ∀ v, v ∈ D) (m : inside P A X)
    (nd : L.Nodup) (y : shore Q A (pts L) X) :
    coded P Q A X (r+1) ∨ ∃ M : List V, M.length ≤ r ∧ shore Q A (pts M) X := by
  classical
  suffices aux : ∀ n, ∀ H : List V, H.length ≤ n → H.Nodup → shore Q A (pts H) X →
      coded P Q A X (r+1) ∨ ∃ M : List V, M.length ≤ r ∧ shore Q A (pts M) X from
    aux _ L (Nat.le_refl _) nd y
  intro n
  induction n with
  | zero => exact fun H b _ t => .inr ⟨H,by omega,t⟩
  | succ n ih =>
    intro H b d t
    by_cases le : H.length ≤ r
    · exact .inr ⟨H,le,t⟩
    by_cases rem : ∃ x ∈ H, shore Q A (pts (H.erase x)) X
    · obtain ⟨x,i,j⟩ := rem
      exact ih _ (by rw [List.length_erase_of_mem i]; omega) (d.erase x) j
    let K := H.take (r+1)
    have kl : K.length = r+1 := by simp [K,Nat.min_eq_left (show r+1 ≤ H.length by omega)]
    let v := fun i : Fin (r+1) => K.get (Fin.cast kl.symm i)
    have vi : ∀ i, v i ∈ H := fun _ => List.take_subset _ _ (List.get_mem _ _)
    let J := fun i => pts (H.erase (v i))
    have g : covers (pts H) J r := by
      refine ⟨fun _ _ h => List.erase_subset h,?_⟩
      intro F c u
      have a : ∃ i, v i ∉ F := by
        apply Classical.byContradiction
        intro no
        have s : K ⊆ F := by
          intro x z
          obtain ⟨j,rfl⟩ := List.mem_iff_get.mp z
          have e : v (Fin.cast kl j) ∈ F := Classical.byContradiction fun f => no ⟨_,f⟩
          exact e
        have := NetRoute.fit ((List.take_sublist _ _).nodup d) s
        change K.length ≤ F.length at this
        omega
      obtain ⟨i,h⟩ := a
      exact ⟨i,fun x f => (List.mem_erase_of_ne (show x ≠ v i from
        fun e => h (e ▸ f))).mpr (u x f)⟩
    obtain ⟨F,a,e⟩ := RankJoin.split q w all t g
    have ex (i) : ∃ U, direct Q P U ∧ F i = meet U A := by
      obtain ⟨U,j,k⟩ := lift q all (a i).1
      refine ⟨U,⟨j,fun z => ?_⟩,k⟩
      have f : P (F i) := p _ _ (fun _ h => (show meet U A _ from k ▸ h).1) z
      have eq := antisym (a i).2 (m.2 _ ⟨f,(a i).1.1.2⟩ (a i).2)
      exact rem ⟨v i,vi i,eq.symm ▸ (a i).1⟩
    left
    refine ⟨fun i => Classical.choose (ex i),fun i => (Classical.choose_spec (ex i)).1,?_⟩
    refine e.trans (funext fun x => propext ⟨fun a i => ?_,fun a i => ?_⟩)
    · exact (Classical.choose_spec (ex i)).2 ▸ a i
    · exact (Classical.choose_spec (ex i)).2.symm ▸ a i

theorem account (p : hereditary P) (q : hereditary Q) (w : rank Q (r+1))
    (all : ∀ v, v ∈ D) (nd : D.Nodup) (m : inside P A X) :
    (∃ U, change P Q U ∧ X = meet U A) ∨ coded P Q A X (r+1) ∨
      ∃ M : List V, M.length ≤ r ∧ shore Q A (pts M) X := by
  classical
  obtain ⟨u,b⟩ := NetDelta.complete p all m.1.1
  have e := NetRoute.recover p m u.1 b
  by_cases t : maximal Q (PrefixEnum.greedy P D X)
  case neg => exact .inl ⟨_,⟨u,t⟩,e⟩
  let U := PrefixEnum.greedy P D X
  let L := D.filter (fun x => decide (U x ∧ ¬A x))
  have l : ∀ x, pts L x ↔ U x ∧ ¬A x := by simp [pts,L,all]
  have a : sub U (union X (pts L)) := by
    intro x i
    by_cases j : A x
    · exact .inl (e.symm ▸ (show meet U A x from ⟨i,j⟩))
    exact .inr ((l x).mpr ⟨i,j⟩)
  right
  apply compress p q w all m (List.filter_sublist.nodup nd : L.Nodup)
  refine ⟨⟨q _ _ (fun x z => z.elim (b x) (fun h => ((l x).mp h).1)) t.1,m.1.2⟩,?_⟩
  intro Y y s x i
  have j := t.2 _ y.1 (comp a (fun v z => z.imp_left (s v))) x (.inl i)
  exact e.symm ▸ (show meet U A x from ⟨j,y.2 x i⟩)

/-- Few deleted points give few maximal restrictions, even when the
    (fixed) points outside the domain are allowed to be numerous. -/
def misses (A X : SetOf V) (m : Nat) :=
  ∃ E : List V, E.length ≤ m ∧ ∀ x, A x → ¬X x → x ∈ E

theorem branch (h : hereditary Q) (w : rank Q (r+1)) (pos : 0 < r)
    (a : Q A) (J : SetOf V) (m : Nat) :
    ∃ F : List (SetOf V), F.length ≤ r^m ∧
      ∀ X, shore Q A J X → misses A X m → X ∈ F := by
  classical
  induction m generalizing A with
  | zero =>
    refine ⟨[A],by simp,?_⟩
    rintro X t ⟨E,b,s⟩
    have e : E = [] := List.eq_nil_of_length_eq_zero (by omega)
    have i : sub A X := fun x p => Classical.byContradiction fun n => by
      have := s x p n
      simp [e] at this
    simp [antisym t.1.2 i]
  | succ m ih =>
    by_cases f : Q (union A J)
    · refine ⟨[A],by simpa using (Nat.pow_pos pos : 0 < r^(m+1)),fun X t _ => ?_⟩
      have e := antisym t.1.2 (t.2 _ ⟨f,reflSub _⟩ t.1.2)
      simp [e]
    obtain ⟨M,c,s,n⟩ := shrink h w a f
    have ex (x : V) := ih (A:=drop A x) (h _ _ (fun _ t => t.1) a)
    let G := fun x => Classical.choose (ex x)
    refine ⟨M.flatMap G,?_ ,?_⟩
    · have b : ∀ x ∈ M, (G x).length ≤ r^m :=
        fun x _ => (Classical.choose_spec (ex x)).1
      apply Nat.le_trans (NetRoute.flat b)
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_right _ c
    rintro X t ⟨E,u,v⟩
    have z : ∃ x ∈ M, ¬X x := by
      apply Classical.byContradiction
      intro no
      exact n (h _ _ (fun x p => p.imp_left fun i => Classical.byContradiction
        fun k => no ⟨x,i,k⟩) t.1.1)
    obtain ⟨x,i,b⟩ := z
    have g := v x (s x i) b
    apply List.mem_flatMap.mpr
    refine ⟨x,i,(Classical.choose_spec (ex x)).2 X ?_ ⟨E.erase x,?_,?_⟩⟩
    · exact ⟨⟨t.1.1,fun y l => ⟨t.1.2 y l,fun e => b (e ▸ l)⟩⟩,
        fun U k => t.2 U ⟨k.1,fun _ l => (k.2 _ l).1⟩⟩
    · rw [List.length_erase_of_mem g]
      omega
    exact fun y l k => (List.mem_erase_of_ne l.2).mpr (v y l.1 k)
end RankCharge
