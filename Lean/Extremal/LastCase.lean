import Ports
open Pivot FivePoint MoonBound Mass RigidMIS FrozenBound PathBound Heavy Cubic TwinCount Ports
open scoped Classical
namespace LastCase
variable {V : Type} {A B : Graph V} {D : List V} {L R : Family V} {x y z w u v : V}

theorem numeric {a b c d e h i j l r t m n : Nat} {Z W U V : Prop}
    (bound : 4*n ≤ 3*m) (sum : t ≤ a+b+c+d+e+h+i+j+l+r)
    (alpha : a ≤ m ∧ (U → a ≤ n)) (beta : b ≤ m ∧ (V → b ≤ n))
    (gamma : c ≤ m ∧ (Z → c ≤ n)) (delta : d ≤ m ∧ (W → d ≤ n))
    (eps : e ≤ m ∧ (Z ∨ U → e ≤ n)) (eta : h ≤ m ∧ (Z ∨ V → h ≤ n))
    (io : i ≤ m ∧ (W ∨ U → i ≤ n)) (jo : j ≤ m ∧ (W ∨ V → j ≤ n))
    (lo : l ≤ n ∧ (l ≠ 0 → Z ∧ W)) (ro : r ≤ n ∧ (r ≠ 0 → U ∧ V))
    (p : Z ∨ W) (q : U ∨ V) (no : Z → W → U → V → False) : t ≤ 7*m := by
  by_cases z : Z <;> by_cases w : W <;> by_cases u : U <;> by_cases v : V <;>
    simp [z,w,u,v] at * <;> omega

theorem seven (b : Simple B) (nd : D.Nodup) (n : 10 ≤ D.length) (cl : Cluster D A B)
    (p : Twin D B x y z w u v) (f : IsFam B D L)
    (hx : ¬Central D B x) (hy : ¬Central D B y) : L.length ≤ 7*g (D.length-6) := by
  have l := missing b f cl.1 p
  have r := missing b f cl.1 (flip b p)
  rw [exFlip D B x y z w u v u,exFlip D B x y z w u v v,←symCross b] at r
  by_cases cross : Cross B z w u v
  · have i : only L y z w = 0 := Classical.byContradiction fun q => (l.2 q).2.2 cross
    have j : only L x u v = 0 := Classical.byContradiction fun q => (r.2 q).2.2 cross
    exact (sum6 b f p i j).2 cross
  have a := exposed b nd cl p hy cross
  have c := exposed b nd cl (flip b p) hx (by rw [←symCross b]; exact cross)
  rw [exFlip D B x y z w u v u,exFlip D B x y z w u v v] at c
  have t := mult b f p
  rw [rev L y z,rev L y w] at t
  have i := boxes b f p x u (by simp) (by simp)
  have j := boxes b f p x v (by simp) (by simp)
  have k := boxes b f p z y (by simp) (by simp)
  have o := boxes b f p w y (by simp) (by simp)
  exact numeric (cost _ n).2.2.2.2.2.1 t
    ⟨i.1,fun q => i.2 (.inr q)⟩ ⟨j.1,fun q => j.2 (.inr q)⟩
    ⟨k.1,fun q => k.2 (.inl q)⟩ ⟨o.1,fun q => o.2 (.inl q)⟩
    (boxes b f p z u (by simp) (by simp)) (boxes b f p z v (by simp) (by simp))
    (boxes b f p w u (by simp) (by simp)) (boxes b f p w v (by simp) (by simp))
    ⟨l.1,fun q => ⟨(l.2 q).1,(l.2 q).2.1⟩⟩ ⟨r.1,fun q => ⟨(r.2 q).1,(r.2 q).2.1⟩⟩
    a c (notFour b cl p)

theorem twins (a : Simple A) (mx : x ∈ D) (my : y ∈ D) (xy : A x y)
    (p : Side D A x y z w) (q : Side D A y x u v) : Twin D A x y z w u v := by
  obtain ⟨d,mz,mw,xz,xw,zw,rz,rw',rx⟩ := p
  obtain ⟨e,mu,mv,yu,yv,uv,_,_,ry⟩ := q
  have t := (rz _ my).mp
  have i : ¬A y z := by
    intro h; have := t (.inr (a.sym _ _ h)); simp at this d; grind
  have j : ¬A y w := by
    intro h; have := (rw' _ my).mp (.inr (a.sym _ _ h)); simp at this d; grind
  exact ⟨by simp [List.cons_subset,mx,my,mz,mw,mu,mv],by simp at d e ⊢; grind,
    xy,xz,xw,zw,yu,yv,uv,rx,ry⟩

theorem expand (s : Atoms.Le A B) (fx : Locked.Fixed A B x) (fy : Locked.Fixed A B y)
    (p : Twin D A x y z w u v) : Twin D B x y z w u v :=
  ⟨p.sub,p.nd,s _ _ p.xy,s _ _ p.xz,s _ _ p.xw,s _ _ p.zw,s _ _ p.yu,s _ _ p.yv,s _ _ p.uv,
    fun i m => by rw [show Near B x i ↔ Near A x i by simp [Near,fx i]]; exact p.rx i m,
    fun i m => by rw [show Near B y i ↔ Near A y i by simp [Near,fy i]]; exact p.ry i m⟩

theorem cluster (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (all : ∀ i, i ∈ D) (n : 9 ≤ D.length) (cl : Cluster D A B) : Goal D A B := by
  rcases cl.2.1 with low|⟨x,mx,cx,fx⟩
  · exact lowDegree a b s nd (by omega) low
  by_cases small : D.length=9
  · exact nine a b s nd small mx cx fx
  have n' : 10 ≤ D.length := by omega
  have low : HeavyAt D A := fun i m =>
    Nat.le_trans (mono D (fun _ _ q => Atoms.inc s q)) (cl.1 i m)
  have cb : cn D B x = 4 := by
    have w : cn D A x ≤ cn D B x := mono D (fun _ _ q => Atoms.inc s q)
    have := cl.1 _ mx; omega
  apply Classical.byContradiction
  intro fail
  have no (i : V) (mi : i ∈ D) (ci : cn D A i = 4) : ¬Central D B i :=
    fun c => fail (center a b s nd n' cl.1 mi ci (rowFix b s cl.1 mi ci all) c)
  apply fail
  intro F nf ok
  let U := fun z => z ∈ D
  let L := inside F (MIS A U)
  let R := inside F (fun S => ¬MIS A U S)
  have eq : F.length = L.length + R.length := (splitLen F _).symm
  have f : IsFam A D L := ⟨nf.sublist List.filter_sublist,fun _ m => (mem.mp m).2⟩
  have r : IsFam B D R := by
    refine ⟨nf.sublist List.filter_sublist,?_⟩
    intro S m
    obtain ⟨t,p⟩ := mem.mp m
    exact Classical.byContradiction fun q => ok S t (iff_of_false p q)
  have j : ¬Big D R := fun h => no x mx cx (centralBig b nd n' cl.1 r h cl mx cb)
  by_cases big : Big D L
  · rcases sideOrClosed a f nd n' big low mx cx with ⟨y,my,z,w,xy,cy,p⟩|closed
    · obtain ⟨u,v,q⟩ := otherSide a nd n' low f big mx cx my cy xy p
      have g1 := twins a mx my xy p q
      have g2 := expand s fx (rowFix b s cl.1 my cy all) g1
      have i := (sum6 a f g1 (shut a f low g1 p.2.2.2.2.2.2.1)
        (shut a f low (flip a g1) q.2.2.2.2.2.2.1)).1
      have l := seven b nd n' cl g2 r (no _ mx cx) (no _ my cy)
      have := (cost _ n').2.2.2.2.1
      omega
    exfalso
    apply no x mx cx
    intro i mi ci
    obtain ⟨k,mk,xk,ik⟩ := cl.2.2 x mx i mi cb ci
    have t : Near A x k := by simpa [Near,fx k] using xk
    have ck : cn D A k = 4 := by
      rcases t with e|e
      · subst k; exact cx
      exact closed.2 k mk e
    have w := rowFix b s cl.1 mk ck all
    exact Atoms.inc s (closed.1 k mk t i mi (by simpa [Near,w i] using ns b ik))
  unfold Big at j big; omega

#print axioms cluster
end LastCase
