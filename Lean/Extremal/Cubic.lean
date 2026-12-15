import Heavy
open Pivot FivePoint MoonBound Mass RigidMIS FrozenBound PathBound Heavy Locked
open scoped Classical
namespace Cubic
variable {V : Type} {A B : Graph V} {D : List V} {L : Family V} {x y z w u v : V}
def Central (D : List V) (B : Graph V) (x : V) :=
  ∀ i ∈ D, cn D B i = 4 → Near B x i

theorem pointRatio (n : Nat) (h : 10 ≤ n) : g (n-1)+g (n-4) ≤ g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    match k with
    | 0 | 1 | 2 => decide
    | k+3 =>
      have t := ih (10+k) (by omega) (by omega)
      rw [show 10+(k+3)-1=10+k-1+3 by omega,show 10+(k+3)-4=10+k-4+3 by omega,
          ←Nat.add_assoc,plus _ (by omega),plus _ (by omega),plus _ (by omega)]
      omega

theorem center (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (n : 10 ≤ D.length) (low : HeavyAt D B)
    (mx : x ∈ D) (cx : cn D A x = 4) (fx : Fixed A B x)
    (c : Central D B x) : Goal D A B := by
  have down (P : V → Prop) (h : ∀ i ∈ D, P i → i ≠ x) (k : 6 ≤ num D P) :
      Limit A B (fun i => i ∈ D ∧ P i) (30*g (num D P)) := by
    have l (i) (m : i ∈ inside D P) : cn (inside D P) B i ≤ 3 := by
      obtain ⟨mi,p⟩ := mem.mp m
      have ne := h i mi p
      have u := low i mi
      have t : cn (inside D P) B i = num D (fun j => P j ∧ Near B i j) := by
        simp [cn,num,inside,List.filter_filter,Function.comp_def,Bool.and_comm]
      rw [t]
      by_cases e : cn D B i = 4
      · have w := strict (P:=fun j => P j ∧ Near B i j) mx (ns b (c _ mi e))
          (fun q => h x mx q.1 rfl) (fun _ _ q => q.2)
        unfold cn at e; omega
      exact Nat.le_trans (mono D (fun _ _ q => q.2)) (show cn D B i ≤ 3 by omega)
    have t := lowDegree a b s (nd.sublist List.filter_sublist) k l
    rw [show (fun i => i ∈ D ∧ P i) = (fun i => i ∈ inside D P) by funext i; simp]; exact t
  have i := omitOne nd mx
  have j : cn D A x + num D (fun z => ¬Near A x z) = D.length := splitLen _ _
  have lo := down (fun z => z ≠ x) (fun _ _ p => p) (by omega)
  have hi := down (fun z => ¬Near A x z) (fun z _ p e => p (.inl e.symm)) (by omega)
  rw [show num D (fun z => z ≠ x) = D.length-1 by omega] at lo
  rw [show num D (fun z => ¬Near A x z) = D.length-4 by omega] at hi
  have e : Away A (fun z => z ∈ D) x = fun z => z ∈ D ∧ ¬Near A x z := by
    funext z; simp [Away,Near,ne_comm]
  rw [←e] at hi
  intro L t p
  have w := branch a b mx fx lo hi L t p
  have q := pointRatio D.length n
  omega

theorem nine (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (n : D.length = 9) (mx : x ∈ D) (cx : cn D A x = 4) (fx : Fixed A B x) :
    Goal D A B := by
  have lo := liftLim a b s nd (U:=skipVertex (fun z => z ∈ D) x)
    (P:=fun z => z ≠ x) (k:=8) (fun _ => Iff.rfl) (by have := omitOne nd mx; omega)
  have hi := liftLim a b s nd (U:=Away A (fun z => z ∈ D) x)
    (P:=fun z => ¬Near A x z) (k:=5) (by simp [Away,Near,ne_comm]) (by
      have : cn D A x + num D (fun z => ¬Near A x z) = D.length := splitLen _ _
      omega)
  intro L t p
  exact Nat.le_trans (branch a b mx fx lo hi L t p) (by rw [n]; decide)

theorem rowFix (b : Simple B) (s : Atoms.Le A B) (low : HeavyAt D B)
    (mx : x ∈ D) (cx : cn D A x = 4) (all : ∀ i, i ∈ D) : Fixed A B x := by
  intro i; refine ⟨s _ _,fun e => ?_⟩
  by_cases eq : x=i
  · subst i; exact (b.loop _ e).elim
  apply Classical.byContradiction; intro no
  have u : cn D A x+1 ≤ cn D B x :=
    strict (all i) (.inr e) (fun h => h.elim eq no) (fun _ _ h => Atoms.inc s h)
  have := low _ mx; omega

theorem smallRow (nd : D.Nodup) (r : Row D A x [x,y,z]) : cn D A x ≤ 3 := by
  have t : inside D (Near A x) ⊆ [x,y,z] :=
    fun _ m => (r _ (mem.mp m).1).mp (mem.mp m).2
  have p := cardList (nd.sublist List.filter_sublist) t (P:=fun _ => True) (by simp)
  rw [fullMass _ (by simp)] at p; exact p


theorem otherSide (a : Simple A) (nd : D.Nodup) (n : 10 ≤ D.length)
    (low : HeavyAt D A) (f : IsFam A D L) (h : Big D L)
    (mx : x ∈ D) (cx : cn D A x = 4) (my : y ∈ D) (cy : cn D A y = 4)
    (xy : A x y) (p : Side D A x y z w) : ∃ u v, Side D A y x u v := by
  obtain ⟨d,mz,mw,xz,xw,zw,rz,rw',rx⟩ := p
  have yz : ¬Near A y z := by
    intro e; have := (rz _ my).mp (ns a e); simp at d this; grind
  rcases sideOrClosed a f nd n h low my cy with ⟨i,mi,u,v,_,_,q⟩|c
  · have l := smallRow nd q.2.2.2.2.2.2.1
    have r := smallRow nd q.2.2.2.2.2.2.2.1
    have t := (q.2.2.2.2.2.2.2.2 x mx).mp (.inr (a.sym _ _ xy))
    simp at t
    rcases t with e|e|e|e
    · exact ((Heavy.ne a xy) e).elim
    · subst i; exact ⟨u,v,q⟩
    · rw [←e] at l; omega
    · rw [←e] at r; omega
  exact (yz (c.1 x mx (.inr (a.sym _ _ xy)) z mz (.inr xz))).elim

theorem centralBig (b : Simple B) (nd : D.Nodup) (n : 10 ≤ D.length)
    (low : HeavyAt D B) (f : IsFam B D L) (h : Big D L)
    (cl : Cluster D A B) (mx : x ∈ D) (cx : cn D B x = 4) : Central D B x := by
  intro i mi ci
  obtain ⟨j,mj,xj,ij⟩ := cl.2.2 x mx i mi cx ci
  rcases sideOrClosed b f nd n h low mx cx with ⟨y,my,z,w,xy,cy,p⟩|c
  · obtain ⟨u,v,q⟩ := otherSide b nd n low f h mx cx my cy xy p
    obtain ⟨_,_,_,_,_,_,rz,rw',rx⟩ := p
    obtain ⟨_,_,_,_,_,_,ru,rv,ry⟩ := q
    have t := (rx _ mj).mp xj
    have k := ns b ij
    simp at t
    rcases t with rfl|rfl|rfl|rfl
    · exact k
    · have l := (ry _ mi).mp k; simp at l
      rcases l with rfl|rfl|rfl|rfl
      · exact .inr xy
      · exact .inl rfl
      · have := smallRow nd ru; omega
      · have := smallRow nd rv; omega
    · have l := (rz _ mi).mp k; simp at l
      apply (rx _ mi).mpr; simp; grind
    · have l := (rw' _ mi).mp k; simp at l
      apply (rx _ mi).mpr; simp; grind
  exact c.1 j mj xj i mi (ns b ij)
#print axioms centralBig
end Cubic
