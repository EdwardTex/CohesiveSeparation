import FiberRank

/- Integer evaluations avoid a finite-field library. Coefficients are
   listed starting with the constant coefficient, with zeros retained. -/
namespace FiberTags
open FiberRank

def value : List Int → Int → Int
  | [], _ => 0
  | c::p, x => c + x * value p x

def quotient (a : Int) : List Int → List Int
  | [] => []
  | _::p => if p = [] then [] else value p a :: quotient a p

theorem length (a : Int) (p : List Int) :
    (quotient a p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    by_cases h : p = []
    · simp [h,quotient]
    have u : 0 < p.length := List.length_pos_iff.mpr h
    rw [quotient,if_neg h,List.length_cons,List.length_cons,ih]
    omega

theorem factor (a x : Int) (p : List Int) :
    value p x - value p a = (x-a) * value (quotient a p) x := by
  induction p with
  | nil => simp [value,quotient]
  | cons c p ih =>
    by_cases h : p = []
    · simp [h,quotient,value]
    rw [quotient,if_neg h,value,value,value,Int.mul_add,
      ← Int.mul_assoc (x-a) x,Int.mul_comm (x-a) x,Int.mul_assoc,← ih,
      Int.mul_sub,Int.sub_mul]
    omega

theorem rebuild (a : Int) (p q : List Int) (l : p.length = q.length)
    (e : value p a = value q a) (u : quotient a p = quotient a q) : p = q := by
  induction p generalizing q with
  | nil => simpa using l.symm
  | cons c p ih =>
    cases q with
    | nil => simp at l
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      by_cases hp : p = []
      · have hq : q = [] := by simpa [hp] using l.symm
        simp [hp,hq,value] at e
        simp [hp,hq,e]
      have hq : q ≠ [] := fun z => hp (by simpa [z] using l)
      rw [quotient,quotient,if_neg hp,if_neg hq] at u
      obtain ⟨v,w⟩ := List.cons.inj u
      have z := ih q l v w
      subst q
      simp only [value] at e
      have : c = b := by omega
      rw [this]

theorem interpolate (L : List Int) (nd : L.Nodup) (p q : List Int)
    (l : p.length = q.length) (b : p.length ≤ L.length)
    (h : ∀ a ∈ L, value p a = value q a) : p = q := by
  induction L generalizing p q with
  | nil =>
    have hp : p = [] := by simpa using b
    simpa [hp] using l.symm
  | cons a T ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    have k := h a (by simp)
    refine rebuild a p q l k (ih t _ _ (by rw [length,length,l])
      (by rw [length]; simp only [List.length_cons] at b; omega) ?_)
    intro x hx
    have nz : x-a ≠ 0 := fun z => n ((Int.sub_eq_zero.mp z) ▸ hx)
    apply (Int.mul_eq_mul_left_iff nz).mp
    rw [←factor,←factor,k,h x (by simp [hx])]

theorem bound (L : List Int) (nd : L.Nodup) (p q : List Int)
    (l : p.length = q.length) (n : p ≠ q) :
    ∃ D : List Int, D.length < p.length ∧
      ∀ j ∈ L, value p j = value q j → j ∈ D := by
  let D := L.filter (fun j => value p j == value q j)
  refine ⟨D,?_,fun j hj e => List.mem_filter.mpr ⟨hj,by simp [e]⟩⟩
  apply Nat.lt_of_not_le
  intro b
  exact n (interpolate D (List.Pairwise.filter _ nd) p q l b
    (fun j hj => eq_of_beq (List.mem_filter.mp hj).2))

theorem realize {V B J Q : Type} (P : Model V B J Q)
    (tests : List J) (nd : tests.Nodup) (all : ∀ j, j ∈ tests)
    (point : J → Int) (inj : ∀ i j, point i = point j → i = j)
    (poly : V → List Int) (d : Nat)
    (len : ∀ x, (poly x).length = d+1)
    (sep : ∀ x y, P.block x = P.block y → poly x = poly y → x = y)
    (read : Q → Int) (ev : ∀ j x, read (P.tag j x) = value (poly x) (point j)) :
    collisions P d := by
  intro x y u ne
  classical
  let T := tests.filter (fun j => decide (P.tag j x = P.tag j y))
  have t : T.Nodup := List.Pairwise.filter _ nd
  refine ⟨T,?_,fun j h => List.mem_filter.mpr ⟨all j,by simp [h]⟩⟩
  apply Nat.le_of_not_lt
  intro b
  have m : (T.map point).Nodup := List.Pairwise.map point
    (fun i j n eq => n (inj i j eq)) t
  apply ne
  apply sep x y u
  refine interpolate _ m _ _ (by rw [len,len]) (by rw [len,List.length_map]; omega) ?_
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have eq : P.tag j x = P.tag j y := of_decide_eq_true (List.mem_filter.mp hj).2
  rw [←ev,←ev,eq]
end FiberTags
