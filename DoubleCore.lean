import DoubleCount
open Layers Flat CoreTruss
open scoped Classical
namespace DoubleBirth
open Part
variable {m : Nat}

def rank : Part → Nat
  | s | F => 1
  | B => 2
  | T => 3
  | R => 4
  | O => 5
  | q => 6
  | _ => 7

def rowAt (k l : Nat) (i j : Part) := adj k i j && decide (l < rank j)
def deg (m k l : Nat) (i : Part) := total m (rowAt k l i)
def live (l : Nat) (v : Node m) := decide (l < rank v.1)

theorem dcount (a : Node m) (k l : Nat) (h : l < rank a.1) :
    (vertices m).countP (fun v => graph k a v && live l v) + diag k a.1 =
    deg m k l a.1 := by
  have t := minusOne (fun v : Node m => rowAt k l a.1 v.1) a
  rw [weighted (rowAt k l a.1)] at t
  have e : (fun v => graph k a v && live l v) =
      (fun v : Node m => rowAt k l a.1 v.1 && decide (v ≠ a)) := by
    funext v; simp [graph,live,rowAt,ne_comm,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  rw [e]; unfold deg diag
  have p : rowAt k l a.1 a.1 = adj k a.1 a.1 := by simp [rowAt,h]
  rw [p] at t; exact t

theorem dense (a : Node m) (l b : Nat) (p : l=0 ∧ b=5 ∨ l=2 ∧ b=6)
    (h : l < rank a.1) :
    (vertices m).countP (fun v => graph 1 a v && live l v) ≥ m+b := by
  have g (i : Part) : l < rank i → b+diag 1 i ≤ deg 0 1 l i ∧
      deg 0 1 l i + 1 ≤ deg 1 1 l i := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases i <;> decide +kernel
  have w := g _ h
  have := dcount a 1 l h
  have := (affine (fun n => deg n 1 l a.1) (fun _ => incr _ _) m).1 w.2
  omega

def cap (i : Part) := if rank i ≤ 2 then 5 else 6
theorem sparse (a : Node m) (h : rank a.1 ≤ 6) :
    (vertices m).countP (fun v => graph 0 a v && live (rank a.1-1) v) ≤ m + cap a.1 := by
  have g (i : Part) : rank i ≤ 6 →
      deg 0 0 (rank i-1) i ≤ cap i+diag 0 i ∧
      deg 1 0 (rank i-1) i ≤ deg 0 0 (rank i-1) i + 1 := by
    cases i <;> decide +kernel
  have e (i : Part) : rank i-1 < rank i := by cases i <;> decide
  have w := g _ h
  have := dcount a 0 _ (e _)
  have := (affine (fun n => deg n 0 (rank a.1-1) a.1) (fun _ => incr _ _) m).2 w.2
  omega

theorem peel {k : Nat} (A : Node m → Bool)
    (ok : ∀ v, A v = true → core (vertices m) (graph 0) k A v = true)
    (a : Node m) (p : A a = true) (h : rank a.1 ≤ 6) : k ≤ m + cap a.1 := by
  suffices w : ∀ n, n ≤ 6 → ∀ i : Node m, rank i.1 ≤ n → A i = true → k ≤ m+cap i.1 from
    w 6 (by decide) a h p
  intro n
  induction n with
  | zero =>
    intro _ i r
    have j (u : Part) : 0 < rank u := by cases u <;> decide
    have := j i.1; omega
  | succ n ih =>
    intro l i r t
    by_cases b : k ≤ m + cap i.1
    · exact b
    apply Nat.le_trans _ (sparse i (by omega))
    apply Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (ok i t)).2)
    apply countMono
    intro v e
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp e
    refine Bool.and_eq_true_iff.mpr ⟨f,decide_eq_true ?_⟩
    by_cases c : rank i.1 - 1 < rank v.1
    · exact c
    have := ih (by omega) v (by omega) g
    unfold cap at b this
    split at b <;> split at this <;> omega

theorem fixedCore (m : Nat) (a : Node m) (k : Nat) :
    Member (vertices m) (graph 1) k a ↔ Member (vertices m) (graph 0) k a := by
  constructor
  · rintro ⟨A,g,c⟩
    refine ⟨A,g,fun i h => Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true ?_⟩⟩
    apply Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (c _ h)).2)
    apply countMono
    intro v p
    obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp p
    exact Bool.and_eq_true_iff.mpr ⟨((edit m).2.2 i v).mpr (.inl e),t⟩
  rintro ⟨A,g,c⟩
  by_cases t : A (rep m q) = true
  · have n : k ≤ m+6 := peel A c _ t (by exact Nat.le_refl _)
    have j (l d) (p : l=0 ∧ d=5 ∨ l=2 ∧ d=6) (h : l < rank a.1) (w : k ≤ m+d) :
        Member (vertices m) (graph 1) k a :=
      ⟨live l,decide_eq_true h,fun i hi => Bool.and_eq_true_iff.mpr
        ⟨hi,decide_eq_true (Nat.le_trans w (dense i l d p (of_decide_eq_true hi)))⟩⟩
    by_cases r : 2 < rank a.1
    · exact j 2 6 (by simp) r n
    have w := peel A c a g (by omega)
    have u (i) : 0 < rank i := by cases i <;> decide
    simp [cap,show rank a.1 ≤ 2 by omega] at w
    exact j 0 5 (by simp) (u _) w
  refine ⟨A,g,fun i h => Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true ?_⟩⟩
  apply Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (c _ h)).2)
  apply countMono
  intro v p
  obtain ⟨e,j⟩ := Bool.and_eq_true_iff.mp p
  apply Bool.and_eq_true_iff.mpr; refine ⟨?_,j⟩
  rcases ((edit m).2.2 i v).mp e with u|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact u
  · contradiction
  contradiction
#print axioms fixedCore
end DoubleBirth
