import Flat
open Layers Flat
namespace TripleShift
variable {V : Type} {L E : List V} {G H : Rel V} {t k : Nat} {x y : V}

-- Both horizons use the same ambient adjacency. Only listed vertices count.
theorem restrictTruss (e : E.length = 3)
    (w : InUnd (L++E) (t+3) G x y) : InUnd L t G x y := by
  obtain ⟨H,sy,sub,ok,m⟩ := w
  refine ⟨H,sy,sub,fun i j a => ?_,m⟩
  have p := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok i j a)).2
  rw [List.countP_append] at p
  have b := List.countP_le_length (l:=E) (p:=U H i j)
  exact Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true (by omega)⟩

theorem restrictCore (e : E.length = 3)
    (w : Member (L++E) G (k+3) x) : Member L G k x := by
  obtain ⟨X,m,ok⟩ := w
  refine ⟨X,m,fun i a => ?_⟩
  have p := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok i a)).2
  rw [List.countP_append] at p
  have b := List.countP_le_length (l:=E) (p:=fun z => G i z && X z)
  exact Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true (by omega)⟩

structure Extra (L E : List V) (G : Rel V) (q : V → Bool) : Prop where
  size : E.length = 3
  outside : ∀ z ∈ L, q z = false
  inside : ∀ z ∈ E, q z = true
  sym : Sym G
  cross : ∀ i j, q i = false → q j = true → G i j = true

variable {q : V → Bool}
theorem extendCore (ex : Extra L E G q) {X : V → Bool} (u : X x = true)
    (inL : ∀ i, X i = true → q i = false)
    (size : k+3 ≤ L.countP X)
    (ok : ∀ i, X i = true → core L G k X i = true) :
    Member (L++E) G (k+3) x := by
  let Y := fun i => X i || q i
  refine ⟨Y,by simp [Y,u],fun i a => Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true ?_⟩⟩
  rw [List.countP_append]
  rcases Bool.or_eq_true_iff.mp a with h|h
  · have b := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok i h)).2
    have p : L.countP (fun z => G i z && X z) ≤ L.countP (fun z => G i z && Y z) := by
      apply countMono; intro z; simp [Y]; exact fun h j => ⟨h,.inl j⟩
    rw [List.countP_eq_length.mpr (fun z hz => by
      simp [Y,ex.inside z hz,ex.cross i z (inL i h) (ex.inside z hz)] :
        ∀ z ∈ E, (G i z && Y z) = true),ex.size]
    omega
  · have p : L.countP X ≤ L.countP (fun z => G i z && Y z) := by
      apply countMono
      intro z hz
      simp [Y,hz,ex.sym i z,ex.cross z i (inL z hz) h]
    omega

def expand (q P : V → Bool) (H : Rel V) : Rel V :=
  fun i j => if q i then P j else if q j then P i else H i j

theorem extendTruss (ex : Extra L E G q) (sy : Sym H) (sub : Sub H G)
    (ok : Sub H (und L t H)) (m : H x y = true)
    (P : V → Bool) (act : ∀ i j, H i j = true → P i = true)
    (old : ∀ i, P i = true → q i = false)
    (deg : ∀ i, P i = true → t+3 ≤ L.countP (H i)) :
    InUnd (L++E) (t+3) G x y := by
  let K := expand q P H
  have no (i : V) (a : q i = true) : P i = false := by
    cases h : P i
    · rfl
    · exact a.symm.trans (old i h)
  have sym : Sym K := by
    intro i j
    cases a : q i <;> cases b : q j <;> simp [K,expand,a,b,sy i j]
    rw [no i a,no j b]
  have incl : Sub H K := by
    intro i j e
    simp [K,expand,old i (act i j e),old j (act j i ((sy j i).trans e)),e]
  have cross (i j : V) (a : q i = true) (p : P j = true) :
      t+3 ≤ L.countP (U K i j) := by
    apply Nat.le_trans (deg j p)
    apply countMono
    intro z h
    have b := act z j ((sy z j).trans h)
    exact Bool.and_eq_true_iff.mpr ⟨by simp [K,expand,a,b],incl j z h⟩
  refine ⟨K,sym,?_,?_,incl _ _ m⟩
  · intro i j h
    by_cases a : q i = true
    · have p : P j = true := by simpa [K,expand,a] using h
      exact (ex.sym i j).trans (ex.cross j i (old j p) a)
    by_cases b : q j = true
    · have p : P i = true := by simpa [K,expand,a,b] using h
      exact ex.cross i j (old i p) b
    apply sub; simpa [K,expand,a,b] using h
  · intro i j h
    refine Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true ?_⟩
    rw [List.countP_append]
    by_cases a : q i = true
    · have p : P j = true := by simpa [K,expand,a] using h
      exact Nat.le_add_right_of_le (cross i j a p)
    by_cases b : q j = true
    · have p : P i = true := by simpa [K,expand,a,b] using h
      rw [show U K i j = U K j i by funext z; simp [U,Bool.and_comm]]
      exact Nat.le_add_right_of_le (cross j i b p)
    have e : H i j = true := by simpa [K,expand,a,b] using h
    have r := of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono L t _ _ incl i j (ok i j e))).2
    have eq : E.countP (U K i j) = E.length := by
      apply List.countP_eq_length.mpr
      intro z hz
      simp [U,K,expand,a,b,ex.inside z hz,act i j e,act j i ((sy j i).trans e)]
    rw [eq,ex.size]; omega

#print axioms extendCore
#print axioms extendTruss
#print axioms restrictCore
#print axioms restrictTruss
end TripleShift
