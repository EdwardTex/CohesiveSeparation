import FaceRing

namespace FaceCycles
open DeltaFamily FaceCount FaceProduct FaceBranch FaceBlocks FaceRing Cone
open Mass (num)
variable {V I : Type} {A : List I} {D : List V} {w n : Nat}

def subsets : List V → List (List V)
  | [] => [[]]
  | x::l => let s := subsets l; s ++ s.map (x :: ·)

theorem subset (D : List V) (X : SetOf V) : MoonBound.inside D X ∈ subsets D := by
  induction D with
  | nil => simp [MoonBound.inside,subsets]
  | cons x l ih =>
    by_cases i : X x
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨_,ih,by simp [MoonBound.inside,i]⟩)
    exact List.mem_append_left _ (by simpa [MoonBound.inside,i] using ih)

def misses (D : List I) (H : V → I → Bool) (L : List V) :=
  D.any fun y => L.all fun x => !(H x y)

def test [DecidableEq V] (D : List V) (A : List I) (H : V → I → Bool) (w : Nat) :=
  (subsets D).all fun L => decide (L.length ≤ w) || misses A H L ||
    L.any fun x => !(misses A H (L.filter (· != x)))

theorem sound [DecidableEq V] (g : Ground D) (a : Ground A) {H : V → I → Bool} (h : test D A H w=true) :
    bounded D w (avoids (fun x y => H x y=true)) := by
  let R := fun x y => H x y=true
  let C := fun A => ∃ y, A=row R y
  have eq (X) : occurs C X ↔ avoids R X := by
    constructor
    · rintro ⟨_,⟨y,rfl⟩,i⟩
      exact ⟨y,i⟩
    exact fun ⟨y,i⟩ => ⟨_,⟨y,rfl⟩,i⟩
  intro X t
  obtain ⟨Y,i,m⟩ := FaceCritical.minimalIn g (fun z => t ((eq X).mp z))
  refine ⟨Y,?_,i,fun a => m.1 ((eq Y).mpr a)⟩
  have b := List.all_eq_true.mp h _ (subset D Y)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true] at b
  rcases b with ((a|e)|⟨x,p,j⟩)
  · exact a
  · obtain ⟨y,_,o⟩ := List.any_eq_true.mp e
    apply False.elim
    apply m.1
    refine (eq Y).mpr ⟨y,fun v l => ?_⟩
    simpa [row,R] using List.all_eq_true.mp o v (Mass.mem.mpr ⟨g.all _,l⟩)
  obtain ⟨y,o⟩ := (eq _).mp (m.2 x (Mass.mem.mp p).2)
  have yes : misses A H ((MoonBound.inside D Y).filter (· != x))=true := by
    apply List.any_eq_true.mpr
    refine ⟨y,a.all _,List.all_eq_true.mpr ?_⟩
    intro v e
    obtain ⟨a,b⟩ := List.mem_filter.mp e
    simpa [row,R] using o v ⟨(Mass.mem.mp a).2,by simpa using b⟩
  simp [yes] at j

def hit (x y : Fin n) : Bool := decide (x.val=y.val ∨ (x.val+1)%n=y.val)

def valid {a n : Nat} (H : Fin a → Fin n → Bool) (w r e : Nat) : Bool :=
  let D := List.finRange a
  let A := List.finRange n
  test D A H w &&
    ((subsets D).all fun L =>
      decide ((A.filter fun y => L.any fun x => H x y).length ≤ 2*L.length+e)) &&
    A.all fun y =>
      decide ((D.filter fun x => !(H x y)).length+r=a) &&
      A.all fun z => y==z || D.any fun x => H x y != H x z

theorem count (D : List V) (B : V → Bool) :
    num D (fun x => B x=true) = (D.filter B).length := by
  simp [num,MoonBound.inside]

theorem build {a r e : Nat} (H : Fin a → Fin n → Bool) (l : 0 < n) (p : 0 < r)
    (h : valid H w r e=true) : Pattern a n w r e := by
  let D := List.finRange a
  let A := List.finRange n
  let R := fun x y => H x y=true
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨u,b⟩ := Bool.and_eq_true _ _ |>.mp u
  have check (y : Fin n) := List.all_eq_true.mp v y (CoreTruss.memFin _)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  have len : D.length=a := List.length_finRange
  refine ⟨_,_,D,A,R,len,List.length_finRange,ground _,ground _,by simpa [A] using l,p,
    ?_,?_,?_,sound (ground _) (ground _) u⟩
  · intro y
    have eq : row R y = fun x => (!H x y)=true := by
      funext x; simp [row,R]
    rw [eq,count,len]; exact (check y).1
  · intro X
    have eq : hits R X = fun y => ((MoonBound.inside D X).any fun x => H x y)=true := by
      funext y; simp [hits,R,D,CoreTruss.memFin]
    rw [eq,count]
    exact of_decide_eq_true (List.all_eq_true.mp b _ (subset D X))
  intro y z eq
  have b := List.all_eq_true.mp (check y).2 z (CoreTruss.memFin _)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne] at b
  rcases b with e|⟨x,_,ne⟩
  · exact e
  have t := congrFun eq x
  simp [row,R] at t
  cases a : H x y <;> cases b : H x z <;> simp [a,b] at t ne

def plane (x y : Fin 7) := hit x y || (x.val+3)%7 == y.val

def doubled (x : Fin 6) (y : Fin 4) :=
  hit (⟨if x.val < 4 then x.val else 2*(x.val-4),by split <;> omega⟩ : Fin 4) y

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem four : Ring 4 2 := build hit (by decide) (by decide) (by decide +kernel)
theorem five : Ring 5 3 := build hit (by decide) (by decide) (by decide +kernel)
theorem six : Ring 6 4 := build hit (by decide) (by decide) (by decide +kernel)
theorem seven : Ring 7 4 := build hit (by decide) (by decide) (by decide +kernel)
theorem fano : Pattern 7 7 3 3 1 := build plane (by decide) (by decide) (by decide +kernel)
theorem thick : Pattern 6 4 2 3 0 := build doubled (by decide) (by decide) (by decide +kernel)
end FaceCycles
