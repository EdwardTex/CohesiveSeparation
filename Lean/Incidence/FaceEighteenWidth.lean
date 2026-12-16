import FaceLayers

namespace FaceEighteenWidth
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {X Y U W : SetOf V} {x : V}

noncomputable def bit (p : Prop) := if p then 1 else 0

/-- At width three each four-set contains at most three active triples. -/
theorem density (g : Ground D) (o : Ground Ω) (her : hereditary F) (l : limit D 3 F)
    (w : bounded D 3 F) (f : sub C F) (s : sub C (layer D U 3)) :
    num Ω C * bin (num D U-3) 1 ≤ bin (num D U) 4 * 3 := by
  let P := fun Y T => C T ∧ sub T Y
  have b (Y) (a : num D Y=4) : num Ω (P Y) ≤ 3 := by
    apply Nat.le_of_not_gt; intro t
    have c := count g Y 3
    rw [a,show bin 4 3=4 by decide] at c
    have r := tight c.2 (show sub (P Y) (layer D Y 3) from fun _ i => ⟨i.2,(s _ i.1).2⟩)
      ((many o).mpr t)
    have j : sub (layer D Y 3) F := by rw [←r]; exact fun _ i => f _ i.1
    have := FaceSpread.conflict (d:=2) (q:=1) (a:=1) g her l (by decide) a j w
    omega
  let R := layer D U 4
  let h := fun T Y => bit (P Y T ∧ R Y)
  have left (T) : (if C T then 1 else 0)*bin (num D U-3) 1 ≤ sum Ω (h T) := by
    by_cases j : C T
    · have z := FaceComplete.extensions (q:=1) g (s _ j).1 (s _ j).2
      rw [if_pos j,Nat.one_mul,show sum Ω (h T)=num Ω (fun Y => P Y T ∧ R Y) from indicator _ _]
      exact (many o).mp (BlockTools.mono (fun _ i => ⟨⟨j,i.2⟩,i.1⟩) z.1)
    rw [if_neg j,Nat.zero_mul]; exact Nat.zero_le _
  have right (Y) : (sum Ω fun T => h T Y) ≤ (if R Y then 1 else 0)*3 := by
    by_cases j : R Y
    · simp only [h,j,and_true,if_true,Nat.one_mul]
      rw [show (sum Ω fun T => bit (P Y T))=num Ω (P Y) from indicator _ _]
      exact b Y j.2
    rw [if_neg j,Nat.zero_mul]
    have z : (fun T => h T Y)=(fun T => if (nil (SetOf V)) T then 1 else 0) := by
      funext T; simp [h,j,nil,bit]
    rw [z,indicator,FaceBlocks.zero]; exact Nat.zero_le _
  have v := FaceMass.compare (D:=Ω) left
  rw [FaceMass.flip,scale,indicator] at v
  have t := Nat.le_trans v (FaceMass.compare right)
  rwa [scale,indicator,cells g o] at t

/-- If every pair in a four-set can be joined to x, a triple in
    that four-set would force an infeasible set of width four. -/
theorem avoid (g : Ground D) (her : hereditary F) (l : limit D 3 F)
    (w : bounded D 3 F) (n : ¬U x)
    (all : ∀ T, layer D U 2 T → F (put T x))
    (i : F W) (r : num D W=3) : ¬sub W U := by
  intro j
  have a : ¬W x := fun m => n (j _ m)
  obtain ⟨Z,t,p,v⟩ := w _ (show ¬F (put W x) by
    intro h; have := l _ h; rw [plus g _ a,r] at this; omega)
  have z : Z x := Classical.byContradiction fun y =>
    v (her _ _ (fun _ e => (p _ e).resolve_right (fun q => y (q ▸ e))) i)
  have m := FaceRows.minus g z
  obtain ⟨T,h,u,b⟩ := fill g (A:=drop Z x) (B:=W) (r:=2)
    (fun _ e => (p _ e.1).resolve_right e.2) (by omega) (by omega)
  apply v (her _ _ _ (all _ ⟨comp u j,b⟩))
  intro y q
  by_cases d : y=x
  · exact .inr d
  exact .inl (h _ ⟨q,d⟩)

theorem complete (o : Ground Ω) (s : Node D C X 1 1 3)
    (n : num D (free C X)=4) : ∀ T, layer D (free C X) 2 T → C (union X T) := by
  have j : Many 6 C := (many o).mpr (FaceFront.full (a:=2) o s (by decide) (by decide))
  let P := fun T => layer D (free C X) 2 T ∧ C (union X T)
  have t : Many 6 P := by
    apply mapMany (fun W T => union X T=W) _ (fun _ _ _ a b => a.symm.trans b) j
    intro W i
    have r := (s.len W i).1
    refine ⟨rest W X,⟨⟨fun _ a => ⟨⟨W,i,a.1⟩,a.2⟩,?_⟩,by rwa [attach r]⟩,attach r⟩
    have := splitSize D r; have := (s.len W i).2; omega
  have z := (count s.sup.g (free C X) 2).2
  rw [n,show bin 4 2=6 by decide] at z
  have e := tight z (show sub P _ from fun _ i => i.1) t
  exact fun T i => (show P T from e.symm ▸ i).2

theorem four (o : Ground Ω) (s : Node D C (nil V) 2 1 3) (her : hereditary F)
    (l : limit D 3 F) (w : bounded D 3 F) (f : sub C F)
    (j : used C x) (n : num D (free (pin C x) (put (nil V) x))=4) : Many 18 C := by
  let U := free (pin C x) (put (nil V) x)
  have a := complete o (shrink s (x:=x) ⟨j,fun q => q.elim⟩) n
  have lift (T) (t : layer D U 2 T) : C (put T x) := by
    have e : union (put (nil V) x) T=put T x := by funext v; simp [put,nil,union,or_comm]
    rw [←e]; exact (a T t).1
  have ban (W) (i : C W) : ¬sub W U :=
    avoid s.sup.g her l w (fun v => v.2 (.inr rfl)) (fun T t => f _ (lift T t)) (f W i)
      (FaceSpread.rows s W i).2
  have r : Many 6 (layer D U 2) := by
    have h := (count s.sup.g U 2).1
    change num D U=4 at n; rwa [n] at h
  obtain ⟨A,m,d⟩ := r
  let Q := fun (i : Fin 6) W => C W ∧ sub (A i) W
  have each (i) : Many 3 (Q i) :=
    s.sup.rows _ ⟨_,lift _ (m i),fun _ b => .inl b⟩ (Nat.le_of_eq (m i).2)
  apply BlockTools.mono (fun _ v => v.elim (fun _ u => u.1)) (multiply (by decide) each ?_)
  intro i j W u v
  have eq (b) (t : Q b W) : A b=(fun y => W y ∧ U y) := by
    have r : sub (A b) (fun y => W y ∧ U y) := fun _ l => ⟨t.2 _ l,(m b).1 _ l⟩
    have z := (FaceSpread.rows s W t.1).2
    obtain ⟨y,p,h⟩ : ∃ y, W y ∧ ¬U y := by
      apply Classical.byContradiction; exact fun n => ban _ t.1
        (fun _ l => Classical.byContradiction fun e => n ⟨_,l,e⟩)
    have a := Mass.strict (P:=fun y => W y ∧ U y) (s.sup.g.all y) p
      (fun l => h l.2) (fun _ _ i => i.1)
    have := Mass.mono D (fun x _ => r x)
    exact same s.sup.g r (by have := (m b).2; omega)
  exact d _ _ ((eq i u).trans (eq j v).symm)

theorem lower : FaceExact.Lower 3 2 1 3 18 := by
  intro V D E P g h l w c
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨C,s,t⟩ := start (d:=2) (q:=1) g l (by decide : 2 ≤ 3) (certificate.mp c)
  have f : sub C (link P E) := fun _ i => (t _ i).1.1
  apply FaceLink.count.mpr
  apply BlockTools.mono (show sub C _ from fun _ i => (t _ i).1)
  by_cases b : ∃ x, used C x ∧ num D (free (pin C x) (put (nil V) x))=4
  · obtain ⟨x,u,v⟩ := b; exact four o s (down h) l w f u v
  have e (x) (u : free C (nil V) x) : 8 ≤ num Ω (pin C x) := by
    have j := shrink s u
    have y := vertices (a:=2) j (by decide)
    have n : num D (free (pin C x) (put (nil V) x)) ≠ 4 := fun z => b ⟨x,u.1,z⟩
    have z := pay Ω j (fun _ i => (many o).mp (FaceFront.rows (shrink j i)))
    omega
  have a := pay Ω s e
  have n := vertices (a:=2) s (by decide)
  rw [FaceSpread.sameFree] at n a
  apply (many o).mpr
  have v := density g o (down h) l w f (FaceSpread.rows s)
  by_cases m : 7 ≤ num D (used C)
  · omega
  have j : num D (used C)=5 ∨ num D (used C)=6 := by omega
  rcases j with r|r <;> rw [r] at v <;> simp [bin] at v <;> omega

theorem exactThree {p : Nat} (l : 3 ≤ p) : FaceExact.Exact p 3 2 1 3 18 :=
  ⟨lower,FaceLayers.upper (b:=2) (a:=2) (q:=1) (by decide) l (by decide) 2⟩
end FaceEighteenWidth
