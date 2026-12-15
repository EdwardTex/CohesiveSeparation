import FaceProduct
import FaceCube

/- A minimal missing p-set at residual object rank p-2.
   At most one of the p disjoint classes needs to pay only one row. -/
namespace FaceDeficit
open DeltaFamily FaceCount FaceProduct FaceBranch Mass Cone
variable {V : Type} {C : Family V} {D : List V} {Z : SetOf V}

def single (C : Family V) (Z : SetOf V) (x : V) :=
  fun W => C W ∧ sub (drop Z x) W

theorem fillTwo {A : Type} {R S : A → Prop} (m : Many 3 R) (few : ¬Many 2 S) :
    Many 2 (fun y => R y ∧ ¬S y) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨L,a,i⟩ := shortlist few
  obtain ⟨T,b,j⟩ := shortlist no
  have v := BlockTools.bound (xs:=L++T) m (by
    intro y h
    apply List.mem_append.mpr
    by_cases t : S y
    · exact .inl (i _ t)
    exact .inr (j _ ⟨h,t⟩))
  rw [List.length_append] at v
  omega

theorem pack (d : Ground D) (miss : ¬occurs C Z)
    (one : ∀ x, Z x → ∃ W, single C Z x W)
    (two : ∀ x y, Z x → Z y → x ≠ y →
      Many 3 (fun W => C W ∧ sub (drop (drop Z x) y) W)) :
    Many (2*num D Z-1) C := by
  by_cases full : ∀ x, Z x → Many 2 (single C Z x)
  · obtain ⟨f,u,v⟩ := enumerate d Z
    have m := multiply (Q:=fun i => single C Z (f i)) (by decide : 0 < 2)
      (fun i => full _ (u i)) (by
        intro i j W a b
        apply v
        apply Classical.byContradiction
        intro ne
        apply miss ⟨W,a.1,?_⟩
        intro x h
        by_cases n : x = f i
        · exact b.2 _ ⟨h,fun e => ne (n.symm.trans e)⟩
        exact a.2 _ ⟨h,n⟩)
    exact BlockTools.mono (fun _ t => t.elim fun _ p => p.1)
      (BlockTools.weaken (by omega) m)
  obtain ⟨x,b⟩ := Classical.not_forall.mp full
  obtain ⟨g,l⟩ := Classical.not_imp.mp b
  obtain ⟨A,a⟩ := one x g
  obtain ⟨f,u,v⟩ := enumerate d (drop Z x)
  let Q := fun i W => C W ∧ sub (drop (drop Z x) (f i)) W ∧ ¬W (f i)
  have children (i) : Many 2 (Q i) := by
    have t := fillTwo (two _ _ g (u i).1 (Ne.symm (u i).2)) l
    refine BlockTools.mono ?_ t
    rintro W ⟨⟨p,q⟩,n⟩
    refine ⟨p,q,fun j => n ⟨p,?_⟩⟩
    intro y h
    by_cases r : y=f i
    · exact r.symm ▸ j
    exact q _ ⟨h,r⟩
  have m := multiply (Q:=Q) (by decide : 0 < 2) children (by
    intro i j W t q
    apply v
    exact Classical.byContradiction fun n => t.2.2 (q.2.1 _ ⟨u _,n⟩))
  have y := BlockTools.addOne A m (fun ⟨i,q⟩ => q.2.2 (a.2 _ (u i)))
  have e : num D (drop Z x)+1 = num D Z := FrozenBound.minus d.nd _ _ (d.all x) g
  apply BlockTools.mono _ (BlockTools.weaken (by omega) y)
  rintro W (rfl|⟨i,q⟩)
  · exact a.1
  exact q.1

/-- Removing one point from the missing set and insisting that it
    occur in every row of the subproblem gives the incidence bound. -/
theorem through (d : Ground D) (miss : ¬occurs C Z)
    (one : ∀ x, Z x → ∃ W, single C Z x W)
    (two : ∀ x y, Z x → Z y → x ≠ y →
      Many 3 (fun W => C W ∧ sub (drop (drop Z x) y) W))
    {a : V} (v : Z a) :
    Many (2*num D Z-3) (fun W => C W ∧ W a) := by
  have e : num D (drop Z a)+1 = num D Z := FrozenBound.minus d.nd _ _ (d.all a) v
  rw [show 2*num D Z-3=2*num D (drop Z a)-1 by omega]
  apply pack d (Z:=drop Z a)
  · rintro ⟨W,⟨p,t⟩,l⟩
    refine miss ⟨W,p,?_⟩
    intro x h
    by_cases b : x=a
    · exact b.symm ▸ t
    exact l _ ⟨h,b⟩
  · rintro x ⟨g,b⟩
    obtain ⟨W,p,t⟩ := one _ g
    exact ⟨W,⟨p,t _ ⟨v,Ne.symm b⟩⟩,fun _ h => t _ ⟨h.1.1,h.2⟩⟩
  rintro x y ⟨g,b⟩ ⟨h,c⟩ n
  apply BlockTools.mono _ (two _ _ g h n)
  rintro W ⟨p,t⟩
  exact ⟨⟨p,t _ ⟨⟨v,Ne.symm b⟩,Ne.symm c⟩⟩,
    fun _ j => t _ ⟨⟨j.1.1.1,j.1.2⟩,j.2⟩⟩
end FaceDeficit

namespace FaceDeficit
open DeltaFamily FaceCount FaceProduct FaceBranch Mass Cone
variable {V : Type} {C : Family V} {D : List V} {Z X : SetOf V}
  {d h n : Nat}

def supported (D : List V) (d : Nat) (C : Family V) :=
  ∀ T, occurs C T → num D T ≤ d → Many 3 (fun W => C W ∧ sub T W)

/-- Pinning one more point can remove at least one row. -/
theorem greedy (g : Ground D) (a : ∀ W U, C W → C U → sub W U → W=U)
    (s : supported D d C) (occ : occurs C X) (le : num D X+n ≤ d) :
    Many (n+3) (fun W => C W ∧ sub X W) := by
  induction n generalizing X with
  | zero => exact s X occ le
  | succ n ih =>
    obtain ⟨A,B,⟨p,i⟩,⟨q,j⟩,ne⟩ := HubTruss.pair
      (BlockTools.weaken (by decide : 2 ≤ 3) (s X occ (by omega)))
    have ex : ∃ x, A x ∧ ¬B x := by
      apply Classical.byContradiction
      exact fun l => ne (a _ _ p q (fun _ t => Classical.byContradiction fun f => l ⟨_,t,f⟩))
    obtain ⟨x,u,v⟩ := ex
    have m := ih (X:=put X x) ⟨_,p,fun _ w => w.elim (i _) (fun t => t.symm ▸ u)⟩
      (by rw [plus g X (fun l => v (j _ l))]; omega)
    rw [show n+1+3=n+3+1 by omega]
    apply BlockTools.mono _ (BlockTools.addOne B m (fun t => v (t.2 _ (.inr rfl))))
    rintro U (rfl|t)
    · exact ⟨q,j⟩
    exact ⟨t.1,fun _ w => t.2 _ (.inl w)⟩

def minimal (C : Family V) (Z : SetOf V) :=
  ¬occurs C Z ∧ ∀ x, Z x → occurs C (drop Z x)

theorem manySmall (g : Ground D) (a : ∀ W U, C W → C U → sub W U → W=U)
    (s : supported D d C) (b : minimal C Z) (low : 2 ≤ num D Z)
    (small : num D Z ≤ d+1) : Many (2*(d+2)) C := by
  obtain ⟨f,u,v⟩ := enumerate g Z
  let n := d+1-num D Z
  have count (i) : Many (n+3) (single C Z (f i)) := by
    have e : num D (drop Z (f i))+1 = num D Z :=
      FrozenBound.minus g.nd _ _ (g.all _) (u i)
    exact greedy g a s (b.2 _ (u i)) (by dsimp [n]; omega)
  have m := multiply (Q:=fun i => single C Z (f i)) (by omega : 0 < n+3) count (by
    intro i j W p q
    apply v
    apply Classical.byContradiction
    intro ne
    apply b.1 ⟨W,p.1,?_⟩
    intro x t
    by_cases e : x = f i
    · exact q.2 _ ⟨t,fun l => ne (e.symm.trans l)⟩
    exact p.2 _ ⟨t,e⟩)
  have le : 2*(d+2) ≤ num D Z*(n+3) := by
    have t := Nat.mul_le_mul_right (n+1) low
    simp only [Nat.mul_succ] at t
    simp only [Nat.mul_succ]
    dsimp [n] at *
    omega
  exact BlockTools.mono (fun _ t => t.elim fun _ p => p.1) (BlockTools.weaken le m)

theorem atLimit (g : Ground D) (s : supported D d C) (b : minimal C Z)
    (size : num D Z = d+2) :
    Many (2*(d+2)-1) C ∧ ∀ x, Z x → Many (2*(d+2)-3) (fun W => C W ∧ W x) := by
  have t (x y) (p : Z x) (q : Z y) (e : x ≠ y) :
      Many 3 (fun W => C W ∧ sub (drop (drop Z x) y) W) := by
    obtain ⟨W,c,i⟩ := b.2 _ p
    refine s _ ⟨_,c,fun _ u => i _ u.1⟩ ?_
    have l : num D (drop Z x)+1 = num D Z := FrozenBound.minus g.nd _ _ (g.all _) p
    have m : num D (drop (drop Z x) y)+1 = num D (drop Z x) :=
      FrozenBound.minus g.nd _ _ (g.all _) ⟨q,Ne.symm e⟩
    omega
  rw [←size]
  exact ⟨pack g b.1 b.2 t,fun _ v => through g b.1 b.2 t v⟩
end FaceDeficit
