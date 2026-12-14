import Crown
namespace Crown
open BiFreeze BicliqueBudget
open scoped Classical
variable {L : Type}

noncomputable def swap (x a z : L) : L := if z=x then a else if z=a then x else z

theorem twice (x a z : L) : swap x a (swap x a z) = z := by
  by_cases e : z=x
  · subst z; by_cases h : a=x <;> simp [swap,h]
  by_cases f : z=a
  · subst z; simp [swap,e]
  simp [swap,e,f]

noncomputable def insert (w : Perm L) (x a : L) : Perm L :=
  ⟨fun z => w.p (swap x a z),fun z => swap x a (w.q z),
    fun z => by simp only [twice,w.pq],fun z => by simp only [w.qp,twice]⟩

theorem existsCycle (T : List L) (nd : T.Nodup) (len : 2 ≤ T.length) :
    ∃ w : Perm L, Cycle w T := by
  induction T with
  | nil => simp at len
  | cons x T ih =>
    obtain ⟨nx,n⟩ := List.nodup_cons.mp nd
    cases T with
    | nil => simp at len
    | cons a l =>
      have ax : a ≠ x := by rintro rfl; simp at nx
      have xa := Ne.symm ax
      by_cases short : l = []
      · subst l
        refine ⟨insert (idPerm L) x a,?_,?_,?_,?_⟩
        · intro z u
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at u
          simp [insert,idPerm,swap,u.1,u.2]
        · intro z m
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl|rfl <;> simp [insert,idPerm,swap,ax]
        · intro z m
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl|rfl <;> simp [insert,idPerm,swap,ax,xa]
        · intro P h i mi j mj
          have ij : P x ↔ P a := by simpa [insert,idPerm,swap] using h x (by simp)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mi mj
          rcases mi with rfl|rfl <;> rcases mj with rfl|rfl <;> simp_all
      have big : 2 ≤ (a::l).length := by cases l <;> simp_all
      obtain ⟨w,o,m,f,c⟩ := ih n big
      let v := insert w x a
      have ma : a ∈ a::l := by simp
      have px : v.p x = w.p a := by simp [v,insert,swap]
      have pa : v.p a = x := by simp [v,insert,swap,ax,o x nx]
      have rest (z : L) (u : z ≠ x) (g : z ≠ a) : v.p z = w.p z := by simp [v,insert,swap,u,g]
      refine ⟨v,?_,?_,?_,?_⟩
      · intro z u
        obtain ⟨b,d⟩ := not_or.mp (mt List.mem_cons.mpr u)
        rw [rest z b (by rintro rfl; contradiction),o z d]
      · intro z u
        rcases List.mem_cons.mp u with rfl|t
        · rw [px]; exact List.mem_cons_of_mem _ (m _ ma)
        by_cases g : z=a
        · subst z; rw [pa]; simp
        rw [rest z (by rintro rfl; contradiction) g]; exact List.mem_cons_of_mem _ (m _ t)
      · intro z u
        rcases List.mem_cons.mp u with rfl|t
        · rw [px]; exact fun e => nx (e ▸ m _ ma)
        by_cases g : z=a
        · subst z; rwa [pa]
        rw [rest z (by rintro rfl; contradiction) g]; exact f _ t
      · intro P h i mi j mj
        have hx := h x (by simp)
        have ha := h a (by simp)
        rw [px] at hx
        rw [pa] at ha
        have old : ∀ z ∈ a::l, P z ↔ P (w.p z) := by
          intro z t
          by_cases g : z=a
          · subst z; exact ha.trans hx
          rw [← rest z (by rintro rfl; contradiction) g]; exact h _ (List.mem_cons_of_mem _ t)
        have connect (z : L) (u : z ∈ x::a::l) : P z ↔ P a := by
          rcases List.mem_cons.mp u with rfl|t
          · exact ha.symm
          exact ⟨c P old z t a ma,c P old a ma z t⟩
        exact ((connect i mi).trans (connect j mj).symm).mp

theorem editCost {w : Perm L} {U T : List L} (nd : (U++T).Nodup)
    (all : ∀ z, z ∈ U++T) (cy : Cycle w T) :
    edits (U++T) (U++T) (graph (idPerm L)) (graph w) = 2*T.length := by
  let D := U++T
  let cost := fun x => card D (fun y => ¬(graph (idPerm L) x y ↔ graph w x y))
  have same (x : L) (nx : x ∉ T) : cost x = 0 := by
    apply List.countP_eq_zero.mpr
    intro y _
    have e : w.q x = x := by simpa [cy.1 x nx] using w.qp x
    simp only [decide_eq_true_eq,pq,e,idPerm]
    simp
  have diff (x : L) (m : x ∈ T) : cost x = 2 := by
    have ne : w.q x ≠ x := by
      intro e
      exact cy.2.2.1 _ m (by simpa [e] using w.pq x)
    have hit : w.q x ∈ D.erase x := (List.mem_erase_of_ne ne).mpr (all _)
    unfold cost card
    rw [(List.perm_cons_erase (show x ∈ D from all _)).countP_eq,
        List.countP_cons,(List.perm_cons_erase hit).countP_eq,List.countP_cons]
    have z : card ((D.erase x).erase (w.q x)) (fun y => ¬(graph (idPerm L) x y ↔ graph w x y)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro y hy
      have a : y ≠ x := fun e => nd.not_mem_erase (e ▸ List.mem_of_mem_erase hy)
      have b : y ≠ w.q x := by rintro rfl; exact (nd.erase x).not_mem_erase hy
      simp [pq,idPerm,a,b]
    unfold card at z
    rw [z]; simp [pq,idPerm,ne,Ne.symm ne]
  have d : total cost T = total (fun _ => 2) T := totalEq (fun x m => diff x m)
  have u : total cost U = total (fun _ => 0) U :=
    totalEq fun x m => same x (fun z => (List.pairwise_append.mp nd).2.2 x m x z rfl)
  change total cost (U++T) = _
  rw [totalApp,d,u,zero,Nat.zero_add]
  generalize T = X
  induction X with
  | nil => rfl
  | cons a l ih => rw [total,List.length_cons,ih]; omega

theorem attain (U T : List L) (nd : (U++T).Nodup)
    (all : ∀ z, z ∈ U++T) (len : 2 ≤ T.length) :
    ∃ G H : Graph L L,
      Frozen (U++T) (U++T) G H ∧
      (∀ x y, G x y → H x y → ∀ t, BMember (U++T) G t x y ↔ BMember (U++T) H t x y) ∧
      edits (U++T) (U++T) G H = 2*T.length ∧
      changed G H U T + 2^U.length*4 = 2*2^(U.length+T.length) := by
  obtain ⟨_,n,dis⟩ := List.pairwise_append.mp nd
  obtain ⟨w,cy⟩ := existsCycle T n len
  refine ⟨graph (idPerm L),graph w,frozenCore _ nd all _ _,?_,editCost nd all cy,
    exactChange n cy (fun x m a => dis x a x m rfl) len⟩
  intro x y p q t
  rw [bitruss _ nd all,bitruss _ nd all]
  simp [p,q]

#print axioms existsCycle
#print axioms attain
end Crown

namespace BiFreeze
open Crown BicliqueBudget
open scoped Classical
variable {L R : Type}
def limit (m b : Nat) : Nat :=
  if b < 4 then 0 else 2*2^m - 4*2^(m-b/2)

theorem zeroChange (G : Graph L R) (U T : List L) : changed G G U T = 0 := by
  have z (X : List L) : delta G G X = 0 := by
    by_cases h : Closed G X <;> simp [delta,loss,h]
  simp only [changed,z,zero]

theorem allBudgets {U T : List L} {V : List R} {G H : Graph L R}
    (all : ∀ x, x ∈ U++T) (vr : ∀ y, y ∈ V) (nd : T.Nodup)
    (same : ∀ x ∈ U, ∀ y, G x y ↔ H x y)
    (ch : ∀ x ∈ T, ∃ y ∈ V, ¬(G x y ↔ H x y)) (fr : Frozen (U++T) V G H)
    {b : Nat} (cost : edits (U++T) V G H ≤ b) :
    changed G H U T ≤ limit (U.length+T.length) b := by
  have k := rowBudget fr ch
  by_cases len : 2 ≤ T.length
  · have wide : Wide T := by
      intro z
      cases T with
      | nil => simp at len
      | cons x xs =>
        cases xs with
        | nil => simp at len
        | cons y l =>
          by_cases e : x=z
          · subst z
            have ne : y ≠ x := fun q => (List.nodup_cons.mp nd).1 (by simp [q])
            exact ⟨y,by simp,ne⟩
          exact ⟨x,by simp,e⟩
    have u := frozenUpper all vr same fr wide len
    have p := Nat.pow_le_pow_right (by decide : 2 > 0)
      (show U.length + T.length - b/2 ≤ U.length by omega)
    rw [limit,if_neg (by omega)]
    omega
  cases T with
  | nil =>
    have eq : G = H := by
      funext x y; apply propext; apply same x _ y; simpa using all x
    rw [eq,zeroChange]; omega
  | cons x l =>
    have eq : l=[] := by cases l <;> simp_all
    subst l
    have f := fullRight vr fr same
    obtain ⟨y,_,bad⟩ := ch x (by simp)
    exact (bad (by simpa [right] using iff_of_eq (congrFun f y))).elim

theorem sharpSquare (U T : List L) (nd : (U++T).Nodup)
    (all : ∀ z, z ∈ U++T) (b : Nat) (big : 2 ≤ U.length+T.length)
    (split : T.length = min (U.length+T.length) (b/2)) :
    ∃ G H : Graph L L, Frozen (U++T) (U++T) G H ∧
      (∀ x y, G x y → H x y → ∀ t, BMember (U++T) G t x y ↔ BMember (U++T) H t x y) ∧
      edits (U++T) (U++T) G H ≤ b ∧
      changed G H U T = limit (U.length+T.length) b := by
  by_cases small : b < 4
  · let G : Graph L L := fun _ _ => False
    have z (D : List L) : edits D (U++T) G G = 0 := by
      unfold edits; induction D with
      | nil => rfl
      | cons x xs ih =>
        rw [total,ih,Nat.add_zero]
        exact List.countP_eq_zero.mpr fun y _ => by simp
    exact ⟨G,G,fun _ _ _ _ => ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩,fun _ _ _ _ _ => Iff.rfl,
      by rw [z]; omega,by rw [zeroChange,limit,if_pos small]⟩
  obtain ⟨G,H,fr,bf,cost,count⟩ := attain U T nd all (by omega)
  refine ⟨G,H,fr,bf,by omega,?_⟩
  rw [limit,if_neg small,show U.length+T.length-b/2=U.length by omega]
  omega
#print axioms allBudgets
#print axioms sharpSquare
end BiFreeze
