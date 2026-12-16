import PeakBox

/- The actual pre-probe host. Bounds on sizes are only needed to
   certify the numerical support margins, not for the decoding. -/
namespace PeakProbe
open BiBoundary BiLoss Cone ButterflyBlock
open TimeWire.Stream (two)

inductive Row (n g : Nat)
  | x
  | z (l : Fin (n+1))
  | guardJ (h : Fin (2*n))
  | guardD (h : Fin (2*n))
  | guardY (h : Fin (if g = 0 then 2*n else 5*n+2))
  | guardE (h : Fin g)
  | code (j : Fin n) (b : Bool)

inductive Col (n m : Nat)
  | base (d : Fin (6*n))
  | pad (c : Fin (10*n))
  | write (j : Fin n)
  | probe (i : Fin m)

variable {n m : Nat} (g : Nat) (M : Fin m → Fin n → Prop) (S : Fin n → Prop)
open Row Col

def graph : Mat (Row n g) (Col n m)
  | x, base _ => True
  | x, write j => S j
  | x, _ => False
  | _, pad _ => True
  | z _, base _ => True
  | z l, write j => j.val < l.val
  | guardJ _, base _ => True
  | guardJ _, write _ => True
  | guardD _, base _ => True
  | guardY _, probe _ => True
  | guardE _, write _ => True
  | code j _, write k => j = k
  | code j _, probe i => M i j
  | _, _ => False

def hit (i : Fin m) (j : Fin n) := S j ∧ M i j

theorem probeCross (i : Fin m) (p : Row n g × Col n m) :
    cross (graph g M S) x (probe i) p ↔
      ∃ j b, hit M S i j ∧ p = (code j b,write j) := by
  rcases p with ⟨a,c⟩
  cases a <;> cases c <;> simp [cross,graph,hit] <;> grind

theorem probeBudget (i : Fin m)
    (single : ∀ j k, hit M S i j → hit M S i k → j = k) :
    few (add (graph g M S) x (probe i)) x (probe i) := by
  apply PeakBox.budget
    (P:=fun r => ∃ j b, hit M S i j ∧ r = code j b)
    (Q:=fun c => ∃ k, hit M S i k ∧ c = write k)
  intro a c u v
  constructor
  · intro p
    obtain ⟨j,b,h,e⟩ := (probeCross g M S i (a,c)).mp ⟨u,v,p⟩
    exact ⟨⟨j,b,h,congrArg Prod.fst e⟩,⟨j,h,congrArg Prod.snd e⟩⟩
  · rintro ⟨⟨j,b,h,rfl⟩,⟨k,g,rfl⟩⟩
    exact single j k h g

theorem readBit (i : Fin m)
    (single : ∀ j k, hit M S i j → hit M S i k → j = k) :
    atLevel (add (graph g M S) x (probe i)) 2 x (probe i) ↔ ∃ j, hit M S i j := by
  rw [BiStream.newCell (by simp [graph]) (nested (probeBudget g M S i single))]
  constructor
  · rintro ⟨f,p,_⟩
    obtain ⟨j,_,h,_⟩ := (probeCross g M S i (f 0)).mp (p 0)
    exact ⟨j,h⟩
  · rintro ⟨j,h⟩
    exact two ((probeCross g M S i _).mpr ⟨j,true,h,rfl⟩)
      ((probeCross g M S i _).mpr ⟨j,false,h,rfl⟩) (by simp)

theorem writeBudget (j : Fin n) (prior : ∀ k, S k → k.val < j.val) :
    few (add (graph g M S) x (write j)) x (write j) := by
  apply PeakBox.profiles (fun c => ∃ k, c = write k)
  intro a h
  cases a with
  | x => exact .inl (fun _ p => p)
  | z l =>
    left
    intro c q
    change j.val < l.val at h
    cases c with
    | write k => exact Nat.lt_trans (prior k q) h
    | _ => simp_all [graph]
  | guardJ _ =>
    left
    intro c q
    cases c <;> simp_all [graph]
  | guardE _ =>
    right; right
    intro c q
    cases c <;> simp_all [graph]
  | code k b =>
    right; left
    intro c q
    change k = j at h
    subst k
    have miss : ¬S j := fun p => Nat.lt_irrefl _ (prior j p)
    cases c <;> simp_all [graph] <;> grind
  | _ => simp [graph] at h


theorem writeEnds (j : Fin n) (prior : ∀ k, S k → k.val < j.val) :
    PeakBox.ends (add (graph 0 M S) x (write j)) x (write j) := by
  apply PeakBox.twoEnds (P:=fun a => graph 0 M S a (base ⟨0,by have := j.isLt; omega⟩))
  have miss : ¬ S j := fun h => Nat.lt_irrefl _ (prior j h)
  intro a c
  cases a <;> try rename_i u; exact Fin.elim0 u
  all_goals cases c <;> simp [graph, miss] <;> grind

theorem backup (y : Col n m) (pos : 0 < n) (miss : ¬graph g M S x y)
    (z0 : Fin (n+1)) (skip : ¬graph g M S (z z0) y)
    (early : ∀ k, S k → k.val < z0.val) :
    intact (graph g M S) x y := by
  rw [backups miss]
  constructor
  · refine ⟨z z0,by simp,skip,?_⟩
    intro c
    cases c <;> simp [graph,early]
    exact early _
  · let c : Col n m := pad ⟨0,by omega⟩
    refine ⟨c,?_,by simp [c,BiLoss.flip,graph],?_⟩
    · intro e
      subst y
      simp [c,graph] at skip
    intro a h
    cases a <;> simp_all [c,BiLoss.flip,graph]

theorem safeWrite (j : Fin n) (prior : ∀ k, S k → k.val < j.val) :
    intact (graph g M S) x (write j) :=
  backup g M S _ (by have := j.isLt; omega) (fun p => Nat.lt_irrefl _ (prior j p))
    ⟨j.val,by omega⟩ (Nat.lt_irrefl _) prior

theorem safeProbe (i : Fin m) (pos : 0 < n) :
    intact (graph g M S) x (probe i) :=
  backup g M S _ pos (by simp [graph]) ⟨n,by omega⟩ (by simp [graph]) (fun k _ => k.isLt)

end PeakProbe
