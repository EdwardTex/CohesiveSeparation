import EdgeBudget
namespace Stability
open Pivot FivePoint MoonBound EdgeBudget
open scoped Classical
variable {V : Type} {A B : Graph V} {D : List V}

-- A witness to degree >= 6, also valid if extra neighbours exist.
def High (G : Graph V) : Prop :=
  ∃ x : V, ∃ W : List V, W.Nodup ∧ W.length = 7 ∧ ∀ z ∈ W, Near G x z

theorem highCap (s : Simple A) (all : ∀ x, x ∈ D) (h : High A) :
    Cap A full (g (D.length-1)+g (D.length-7)) := by
  obtain ⟨x,W,nd,len,near⟩ := h
  intro F n ok
  let p := fun S : V → Prop => decide (S x)
  have a : (F.filter p).length ≤ g (D.length-7) := by
    rw [← len]
    apply pattern s all (n.sublist List.filter_sublist)
      (fun S m => ok S (List.mem_filter.mp m).1) W nd
    intro S ms T mt z m
    have u : S x := of_decide_eq_true (List.mem_filter.mp ms).2
    have v : T x := of_decide_eq_true (List.mem_filter.mp mt).2
    rcases near _ m with e|e
    · subst z; exact ⟨fun _ => v,fun _ => u⟩
    exact ⟨fun b => ((ok S (List.mem_filter.mp ms).1).2.1 x z u b e).elim,
           fun b => ((ok T (List.mem_filter.mp mt).1).2.1 x z v b e).elim⟩
  have b : (F.filter (fun S => !(p S))).length ≤ g (D.length-1) := by
    apply pattern s all (n.sublist List.filter_sublist)
      (fun S m => ok S (List.mem_filter.mp m).1) [x] (by simp)
    intro S ms T mt z m
    have e := List.mem_singleton.mp m
    subst z
    simp [p] at ms mt; simp [ms.2,mt.2]
  rw [partition F p]
  omega

theorem highPair (sa : Simple A) (sb : Simple B) (all : ∀ x, x ∈ D)
    (ha : High A) (hb : High B) (n : 9 ≤ D.length)
    {L R : Family V} (d : Diff A B L R) :
    3*(L.length+R.length) ≤ 5*g D.length := by
  have a := highCap sa all ha L d.left (fun S m => (d.new S m).1)
  have b := highCap sb all hb R d.right (fun S m => (d.gone S m).1)
  have i := plus (D.length-7) (by omega)
  have j := plus (D.length-4) (by omega)
  rw [show D.length-7+3=D.length-4 by omega] at i
  rw [show D.length-4+3=D.length-1 by omega] at j
  rcases ratio _ (by omega : 5 ≤ D.length) with r|r <;> omega

-- Integer certificates for the exponential stability estimate.
-- s = 69337/100000 > 3^(-1/3), a = 9909/10000.
def test (d l : Nat) : Prop :=
  let u := 1+3*l
  let v := d+1+3*(d-l)*(d-1)
  69337*100000^d*10000^u*9909^v + 69337^(d+1)*10000^v*9909^u ≤
    100000^(d+1)*9909^(u+v)
instance (d l : Nat) : Decidable (test d l) := by unfold test; infer_instance

set_option maxHeartbeats 2000000 in
theorem constants :
    3*69337^3 > 100000^3 ∧
    8*10000^6 ≤ 9*9909^6 ∧
    3*9^3*9909^(53*3) < 8^3*10000^(53*3) ∧
    ∀ d l : Fin 6, 3 ≤ d.val → l.val ≤ d.val → test d.val l.val := by decide

#print axioms highPair
#print axioms constants
end Stability
