import OneChange
import ExactChannels
open Layers Flat CoreTruss
open scoped Classical
noncomputable section
namespace DoubleBirth
inductive Part where
  | X | Y | Z | B | P | R | x | y | z | w | q | s | T | O | F
  deriving DecidableEq, Repr
open Part
def parts := [X,Y,Z,B,P,R,x,y,z,w,q,s,T,O,F]
theorem complete (i : Part) : i ∈ parts := by cases i <;> decide
theorem nodup : parts.Nodup := by decide

-- r = m + 3. Every part is nonempty.
def size (m : Nat) : Part → Nat
  | X | Y | Z => m+2
  | B => m+1
  | P | R => m+4
  | _ => 1

abbrev Node (m : Nat) := Sigma (fun i => Fin (size m i))
variable {m : Nat}
def rep (m : Nat) (i : Part) : Node m :=
  ⟨i,⟨0,by cases i <;> simp [size]⟩⟩
def group (m : Nat) (i : Part) : List (Node m) :=
  (List.finRange (size m i)).map (Sigma.mk i)
def vertices (m : Nat) := parts.flatMap (group m)
theorem groupMem (i : Part) (v : Node m) : v ∈ group m i ↔ v.1=i := by
  rcases v with ⟨j,v⟩
  constructor
  · intro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    exact (congrArg Sigma.fst e).symm
  · intro h; change j=i at h; subst j
    exact List.mem_map.mpr ⟨v,memFin _,rfl⟩
theorem all (v : Node m) : v ∈ vertices m :=
  List.mem_flatMap.mpr ⟨v.1,complete _,(groupMem _ _).mpr rfl⟩

theorem distinct (m : Nat) : (vertices m).Nodup := by
  suffices h : ∀ l : List Part, l.Nodup → (l.flatMap (group m)).Nodup from h _ nodup
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro d
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have t := ndMap (ndFin (size m i)) (Sigma.mk (β:=fun j => Fin (size m j)) i)
      (by intro u v e; exact eq_of_heq (Sigma.mk.inj e).2)
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨t,ih b,?_⟩
    rintro u h v k rfl
    obtain ⟨j,p,g⟩ := List.mem_flatMap.mp k
    have e := ((groupMem i u).mp h).symm.trans ((groupMem j u).mp g)
    exact a (e.symm ▸ p)

def total (m : Nat) (p : Part → Bool) :=
  (parts.map (fun i => if p i then size m i else 0)).sum

theorem weighted (p : Part → Bool) :
    (vertices m).countP (fun v => p v.1) = total m p := by
  unfold vertices total
  rw [List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,group,List.countP_map,Function.comp_def]
  cases h : p i <;> simp

theorem length (m : Nat) : (vertices m).length = 6*(m+3)+6 := by
  have t := weighted (m:=m) (fun _ => true)
  simp [total,parts,size] at t; omega

-- 0 absent, 1..6 peeling round, 7 survives, 8 inserted.
def code : Part → Part → Nat
  | B,x | x,B => 1
  | w,x | x,w => 2
  | x,y | y,x => 3
  | x,Z | Z,x | y,Z | Z,y => 4
  | X,Z | Z,X | Y,Z | Z,Y | Y,x | x,Y => 5
  | X,Y | Y,X | Y,z | z,Y => 6
  | B,B | P,P | R,R | B,q | q,B | B,s | s,B | B,w | w,B
  | P,X | X,P | P,w | w,P | P,y | y,P | P,z | z,P | R,x | x,R
  | R,z | z,R | X,y | y,X | X,z | z,X | q,s | s,q | q,w | w,q
  | B,F | F,B | B,T | T,B | P,O | O,P | P,q | q,P | R,O | O,R | R,T | T,R
  | F,q | q,F | F,s | s,F | F,T | T,F | F,w | w,F | O,q | q,O | O,x | x,O
  | s,T | T,s | T,w | w,T | T,x | x,T
  | s,w | w,s | w,y | y,w | x,z | z,x => 7
  | x,q | q,x => 8
  | _,_ => 0

def adj (k : Nat) (i j : Part) := decide (code i j ≠ 0 ∧
  (k=0 ∨ (k ≤ code i j ∧ code i j ≤ 7)))
def graph (k : Nat) : Rel (Node m) := fun a b => adj k a.1 b.1 && decide (a ≠ b)
theorem cs (i j : Part) : code i j = code j i := by cases i <;> cases j <;> rfl
theorem sym (k : Nat) : Sym (graph (m:=m) k) := by
  intro a b; simp [graph,adj,cs a.1 b.1,ne_comm]
theorem loop (a : Node m) (k : Nat) : graph k a a = false := by simp [graph]
theorem one (a : Node m) (h : size m a.1 = 1) : a = rep m a.1 := by
  rcases a with ⟨i,j⟩; change size m i = 1 at h
  apply congrArg (Sigma.mk i); apply Fin.ext
  change j.val = 0; omega

set_option maxHeartbeats 1500000 in
theorem edit (m : Nat) : Single (graph 1) (graph 0) (rep m x) (rep m q) := by
  have ins (i j : Part) : adj 0 i j = true ↔ adj 1 i j = true ∨
      (i=x ∧ j=q) ∨ (i=q ∧ j=x) := by cases i <;> cases j <;> decide +kernel
  have ne : rep m x ≠ rep m q := by
    intro h; have e := congrArg Sigma.fst h; contradiction
  have eq (a : Node m) (i : Part) (t : size m i=1) : a.1=i ↔ a=rep m i := by
    constructor
    · rintro rfl; exact one _ t
    · rintro rfl; rfl
  refine ⟨ne,by change (false && _) = false; rfl,?_⟩
  intro a b
  simp only [graph,Bool.and_eq_true,decide_eq_true_eq,ins,eq a x rfl,eq a q rfl,eq b x rfl,eq b q rfl]
  grind

def support (m k : Nat) (i j : Part) :=
  total m (fun l => adj k i l && adj k j l)
def diag (k : Nat) (i : Part) := if adj k i i then 1 else 0

theorem minusOne (p : Node m → Bool) (a : Node m) :
    (vertices m).countP (fun z => p z && decide (z ≠ a)) + (if p a then 1 else 0) =
      (vertices m).countP p := by
  have e := (distinct m).erase a
  have h := List.perm_cons_erase (all a)
  rw [h.countP_eq,h.countP_eq,List.countP_cons,List.countP_cons]
  have t : (List.erase (vertices m) a).countP (fun z => p z && decide (z ≠ a)) =
      (List.erase (vertices m) a).countP p := by
    apply List.countP_congr
    intro z l
    have n : z ≠ a := by rintro rfl; exact List.Nodup.not_mem_erase (distinct m) l
    simp [n]
  rw [t]; simp

theorem measure (k : Nat) (a b : Node m) (e : graph k a b = true) :
    (vertices m).countP (U (graph k) a b) + diag k a.1 + diag k b.1 = support m k a.1 b.1 := by
  have h := (Bool.and_eq_true_iff.mp e).1
  have g := (Bool.and_eq_true_iff.mp (((sym k) b a).trans e)).1
  have ne := of_decide_eq_true (Bool.and_eq_true_iff.mp e).2
  let p := fun z : Node m => adj k a.1 z.1 && adj k b.1 z.1
  have t := minusOne p b
  have u := minusOne (fun z => p z && decide (z ≠ b)) a
  have l : U (graph k) a b = fun z => (p z && decide (z ≠ b)) && decide (z ≠ a) := by
    funext z; simp [U,graph,p,ne_comm,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
  have i : (vertices m).countP p = support m k a.1 b.1 := weighted (m:=m) (fun z => adj k a.1 z && adj k b.1 z)
  rw [l,←i]
  unfold diag
  simp only [p,h,g,decide_eq_true ne,Bool.true_and,Bool.and_true] at t u ⊢
  omega

theorem incr (p : Part → Bool) (m : Nat) :
    total (m+1) p + total 0 p = total m p + total 1 p := by
  have step (l : List Part) :
      (l.map (fun i => if p i then size (m+1) i else 0)).sum +
      (l.map (fun i => if p i then size 0 i else 0)).sum =
      (l.map (fun i => if p i then size m i else 0)).sum +
      (l.map (fun i => if p i then size 1 i else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      have t : size (m+1) i + size 0 i = size m i + size 1 i := by cases i <;> simp [size] <;> omega
      cases p i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  exact step parts

def enough (k d : Nat) (i j : Part) : Bool :=
  !adj k i j || decide (d + diag k i + diag k j ≤ support 0 k i j ∧
    support 0 k i j + 1 ≤ support 1 k i j)
def early (i j : Part) : Bool :=
  let k := code i j
  decide (k=0 ∨ 7 ≤ k ∨ (support 0 k i j < 3+diag k i+diag k j ∧
    support 1 k i j ≤ support 0 k i j + 1))

set_option maxHeartbeats 4000000 in
theorem table (i j : Part) :
    (enough 0 3 i j && enough 1 2 i j && enough 7 3 i j && early i j) = true := by
  cases i <;> cases j <;> decide +kernel
