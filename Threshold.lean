import SaturationExact
open Layers Flat Pivot FivePoint MoonBound Mass Tight SaturationExact PathBound
open scoped Classical
namespace Threshold
variable {V : Type} {D : List V} {G H : Rel V}

theorem single (a : Sym G) (b : Sym H) (all : ∀ i, i ∈ D)
    {E : List (V×V)} (p : Insert G H E) (budget : E.length ≤ 1)
    {F : Family V} (nf : F.Nodup) (ok : ∀ S ∈ F, Change D G H S) :
    F.length ≤ 3*g (D.length-2) := by
  cases E with
  | nil =>
    have e : G=H := by
      funext i j; have := p.2 i j; simp at this; exact this.symm
    subst H
    have : F = [] := List.eq_nil_iff_forall_not_mem.mpr fun S m => ok _ m Iff.rfl
    simp [this]
  | cons e es =>
    have : es=[] := by simpa using budget
    subst es; obtain ⟨x,y⟩ := e
    have xy : x ≠ y := (p.1 (x,y) (by simp)).1
    have nx : negG G x y := ⟨xy,by simp [(p.1 (x,y) (by simp)).2]⟩
    let L := inside F (MaxOn H D)
    let R := inside F (fun S => ¬MaxOn H D S)
    have eq : F.length = L.length + R.length := (splitLen F _).symm
    have k : full = (fun i : V => i ∈ D) := funext fun i => propext (iff_of_true trivial (all i))
    have f : IsFam (negG H) D L := by
      refine ⟨nf.sublist List.filter_sublist,fun S m => ?_⟩
      rw [←k,←bridge all]; exact (mem.mp m).2
    have r : IsFam (negG G) D R := by
      refine ⟨nf.sublist List.filter_sublist,fun S m => ?_⟩
      rw [←k,←bridge all]
      exact Classical.byContradiction fun c => ok _ (mem.mp m).1 (iff_of_false c (mem.mp m).2)
    have h (S) (m : S ∈ L) : S x ∧ S y := by
      have t := (mem.mp m).2
      have w : ¬MaxOn G D S := fun q => ok _ (mem.mp m).1 (iff_of_true q t)
      have g := FivePoint.hit (update p) ((bridge all S).mp t) (fun q => w ((bridge all S).mpr q))
      simpa using g
    have i : L.length ≤ g (D.length-2) := by
      have w := fixedList (simpleNeg b) f (fun _ => True) [x,y] (by simp [xy])
        (by simp [List.cons_subset,all]) (by
          intro S m _ T n _; simp [(h _ m).1,(h _ m).2,(h _ n).1,(h _ n).2])
      rw [fullMass _ (by simp)] at w; exact w
    have hit (S) (m : S ∈ R) : S x ∨ S y := by
      apply Classical.byContradiction; intro no
      apply (mem.mp m).2
      rw [bridge all]
      have t := r.2 S m; rw [←k] at t
      refine ⟨t.1,fun u v l o e => t.2.1 u v l o ((update p).1 u v e),?_⟩
      intro u l
      rcases t.2.2 u l with s|⟨v,o,e⟩
      · exact .inl s
      refine .inr ⟨v,o,?_⟩
      apply Classical.byContradiction; intro q
      have := (update p).2.2 u v e q; simp at this; grind
    have l : 2 ≤ cn D (negG G) x := cardList (W:=[x,y]) (by simp [xy])
      (by simp [List.cons_subset,all]) (by simp [Near,nx])
    have j : 2 ≤ cn D (negG G) y := cardList (W:=[y,x]) (by simp [Ne.symm xy])
      (by simp [List.cons_subset,all]) (by simp [Near,(simpleNeg a).sym _ _ nx])
    have w := union (P:=fun _ => True) (Q:=fun S => S x) (R:=fun S => S y) R
      (fun S m _ => hit S m)
    rw [fullMass _ (by simp)] at w
    have := Mass.take (simpleNeg a) r l; have := Mass.take (simpleNeg a) r j; omega

theorem gap (n : Nat) (hn : 9 ≤ n) : 3*g (n-2) < 5*g (n-3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    match k with
    | 0 | 1 | 2 => decide
    | k+3 =>
      have t := ih (9+k) (by omega) (by omega)
      rw [show 9+(k+3)-2=9+k-2+3 by omega,show 9+(k+3)-3=9+k-3+3 by omega,
        plus _ (by omega),plus _ (by omega)]; omega

theorem iff_budget (n b : Nat) (hn : 9 ≤ n) :
    Realized n b (5*g (n-3)) ↔ 2 ≤ b := by
  refine ⟨?_,fun h => (saturation n b hn h).1⟩
  rintro ⟨V,D,G,H,E,L,t,_,all,a,c,_,p,l,_,_,nf,eq,len⟩
  by_cases h : 2 ≤ b
  · exact h
  have w := single a c all p (by omega) nf (fun S m => (eq S).mp m)
  rw [t] at w; have := gap n hn; omega
#print axioms iff_budget
end Threshold
