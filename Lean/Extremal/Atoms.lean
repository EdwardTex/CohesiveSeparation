import RigidMIS
open Pivot FivePoint MoonBound Mass RigidMIS
open scoped Classical
namespace Atoms
variable {V : Type} {A B : Graph V} {L R : Family V} {D : List V} {x y : V}
def Le (A B : Graph V) := ∀ i j, A i j → B i j
theorem inc (s : Le A B) {x y} (e : Near A x y) : Near B x y :=
  e.elim Or.inl (fun t => Or.inr (s _ _ t))

theorem mass (a : Simple A) (f : IsFam A D L) (P : (V → Prop) → Prop) (Q : V → Prop)
    (hit : ∀ S ∈ L, P S → ∃ z ∈ D, Q z ∧ S z) {k : Nat}
    (le : ∀ z ∈ D, Q z → k ≤ cn D A z) :
    9*num L P ≤ num D Q * band D.length k := by
  have l : num L P ≤ num D Q * g (D.length-k) := by
    apply massCover L (inside D Q) P (fun z S => S z)
    · intro S m b
      obtain ⟨z,p,q,r⟩ := hit S m b
      exact ⟨z,mem.mpr ⟨p,q⟩,r⟩
    intro z t
    obtain ⟨m,b⟩ := mem.mp t
    exact Nat.le_trans (mono L (fun _ _ c => c.2)) (Mass.take a f (le z m b))
  by_cases h : ∃ z ∈ D, Q z
  · obtain ⟨z,m,u⟩ := h
    have w := offset (Nat.le_trans (le z m u) (maxMass _ _))
    exact Nat.le_trans (Nat.mul_le_mul_left _ l) (by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ w)
  have z : num D Q = 0 := List.length_eq_zero_iff.mpr
    (List.eq_nil_iff_forall_not_mem.mpr (fun z m => h ⟨z,(mem.mp m).1,(mem.mp m).2⟩))
  rw [z,Nat.zero_mul] at l; omega

theorem isolated (a : Simple A) (f : IsFam A D L) (_nd : D.Nodup)
    (c : Clean D A) (big : 8*K D.length < 9*(9*L.length))
    (m : x ∈ D) (n : y ∈ D) (e : ¬Near A x y) :
    5 ≤ cn D A x + cn D A y := by
  by_cases bad : cn D A x=2 ∧ cn D A y=2
  · have w (i j) (u : i ∈ D) (v : j ∈ D) (p : Near A x i) (q : Near A y j) :
        4 ≤ num D (fun z => Near A i z ∨ Near A j z) := by
      have b : cn D A x + cn D A y ≤ num D (fun z => Near A i z ∨ Near A j z) :=
        disj D (fun z r s t => e ((c.2 x m z r s y n).mpr (ns a t)))
          (fun z r s => .inl ((c.2 x m i u p z r).mp s))
          (fun z r t => .inr ((c.2 y n j v q z r).mp t))
      omega
    have z : num L (fun _ => True) ≤ num D (Near A x) * (num D (Near A y)*g (D.length-4)) := by
      apply massCover L (inside D (Near A x)) _ (fun i S => S i)
      · intro S s _
        obtain ⟨i,u,p,t⟩ := hit a f m s
        exact ⟨i,mem.mpr ⟨u,p⟩,t⟩
      intro i hi
      apply massCover L (inside D (Near A y)) _ (fun j S => S j)
      · intro S s _
        obtain ⟨j,v,q,t⟩ := hit a f n s
        exact ⟨j,mem.mpr ⟨v,q⟩,t⟩
      intro j hj
      obtain ⟨u,p⟩ := mem.mp hi
      obtain ⟨v,q⟩ := mem.mp hj
      apply mask a f _ _ (w i j u v p q)
      intro S s l T t r k _ g
      exact g.elim (fun h => (sel f s l.1.2 h).trans (sel f t r.1.2 h).symm)
        (fun h => (sel f s l.2 h).trans (sel f t r.2 h).symm)
    have r := (c.1 x m).resolve_left (by omega)
    have h := arith D.length (by omega)
    have t := offset (Nat.le_trans (w x y m n (.inl rfl) (.inl rfl)) (maxMass _ _))
    rw [fullMass _ (by simp)] at z
    unfold band at h; unfold cn at bad; rw [bad.1,bad.2] at z; omega
  have := c.1 x m; have := c.1 y n; omega

def Blank (P : V → Prop) (S : V → Prop) := ∀ i, P i → ¬S i

theorem skip (b : Simple B) (s : Le A B) (f : IsFam B D R)
    (_nd : D.Nodup) (a : Simple A) (c : Clean D A)
    (m : x ∈ D) {y : V} (n : y ∈ D) (_e : Near A x y)
    {t : Nat} (cost : num D (fun z => Near B y z ∧ ¬Near A x z) ≤ t)
    {k : Nat} (lower : ∀ z ∈ D, ¬Near A x z → k ≤ cn D A x + cn D A z) :
    9*num R (Blank (Near A x)) ≤ t*band D.length k := by
  let Q := fun z => Near B y z ∧ ¬Near A x z
  have w : num R (Blank (Near A x)) ≤ num D Q * g (D.length-k) := by
    apply massCover R (inside D Q) _ (fun z S => S z)
    · intro S r h
      obtain ⟨z,u,v,j⟩ := hit b f n r
      exact ⟨z,mem.mpr ⟨u,v,fun p => h _ p j⟩,j⟩
    intro z p
    obtain ⟨u,_,v⟩ := mem.mp p
    have j : cn D A x + cn D A z ≤ num D (fun i => Near A x i ∨ Near B z i) :=
      disj D (fun i l t q => v ((c.2 x m i l t z u).mpr (ns a q))) (fun _ _ h => .inl h)
        (fun _ _ h => .inr (inc s h))
    apply mask b f _ _ (Nat.le_trans (lower z u v) j)
    intro S r h T r' h' i _ t
    rcases t with h1|h1
    · exact iff_of_false (h.1 i h1) (h'.1 i h1)
    exact (sel f r h.2 h1).trans (sel f r' h'.2 h1).symm
  by_cases l : k ≤ D.length
  · exact Nat.le_trans (Nat.mul_le_mul_left 9 w) (by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul cost (offset l))
  have j : num D Q = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z p
    obtain ⟨u,_,v⟩ := mem.mp p
    have h : cn D A x + cn D A z ≤ num D (fun _ => True) :=
      disj D (fun i l t q => v ((c.2 x m i l t z u).mpr (ns a q))) (by simp) (by simp)
    have := maxMass D (fun _ => True)
    have := lower z u v; omega
  rw [j,Nat.zero_mul] at w; omega

def rate (n : Nat) := if n%3=0 then 14 else 15
theorem costs (n : Nat) (r : n%3 ≠ 1) :
    18*(3*band n 4 + (if n%3=0 then band n 6 else band n 5)) ≤ rate n * K n ∧
    18*(3*band n 5 + band n 3) ≤ rate n * K n ∧
    (n%3=2 → 18*(2*band n 3 + band n 5) ≤ rate n * K n ∧
      18*(2*band n 4+2*band n 5) ≤ rate n * K n ∧
      18*(2*band n 5+band n 2) ≤ rate n * K n) ∧
    18*(2*band n 3) ≤ rate n * K n ∧
    (n%3=2 → 18*band n 2 ≤ rate n * K n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 2 | 3 | 5 => decide +revert
    | 1 | 4 => omega
    | j+6 =>
      have h := ih (j+3) (by omega) (by omega)
      have s (k : Nat) (u : k ≤ 6) : band (j+6) k = 3*band (j+3) k := by
        unfold band; rw [show j+6+6-k=j+3+6-k+3 by omega,plus _ (by omega)]
      rw [show K (j+6) = 3*K (j+3) from Kshift _,s 2 (by decide),s 3 (by decide),
          s 4 (by decide),s 5 (by decide),s 6 (by decide)]
      unfold rate at *
      by_cases q : (j+3)%3=0
      · simp only [q,if_true,show (j+6)%3=0 by omega] at h ⊢; omega
      simp only [q,if_false,show (j+6)%3≠0 by omega] at h ⊢; omega

theorem missed (a : Simple A) (b : Simple B) (s : Le A B) (nd : D.Nodup)
    (f : IsFam A D L) (r : IsFam B D R) (u : D.length%3 ≠ 1)
    (big : 8*K D.length < 9*(9*L.length)) (m : x ∈ D)
    (lost : ∃ S ∈ R, Blank (Near A x) S) :
    18*(9*R.length) ≤ rate D.length * K D.length := by
  have c := rigid a nd f u big
  let P := Near A x
  let t := fun y => num D (fun z => Near B y z ∧ ¬P z)
  obtain ⟨y,hy,lo⟩ := minimum t (List.ne_nil_of_mem (mem.mpr ⟨m,Or.inl rfl⟩ : x ∈ inside D P))
  obtain ⟨n,e⟩ := mem.mp hy
  obtain ⟨S,hs,bs⟩ := lost
  have pos : 1 ≤ t y := by
    obtain ⟨z,v,i,j⟩ := hit b r n hs
    exact one v ⟨i,fun p => bs _ p j⟩
  have v (z : V) (l : z ∈ D) (p : P z) : cn D A x + t y ≤ cn D B z := by
    apply Nat.le_trans (Nat.add_le_add_left (lo z (mem.mpr ⟨l,p⟩)) _)
    exact disj D (fun _ _ h q => q.2 h)
      (fun i j h => inc s ((c.2 x m z l p i j).mp h)) (fun _ _ h => h.1)
  have branch (k : Nat) (w : k ≤ cn D A x + t y) :
      9*num R (fun S => ¬Blank P S) ≤ cn D A x * band D.length k := by
    apply mass b r _ P _ (fun z l p => Nat.le_trans w (v z l p))
    intro T h z
    apply Classical.byContradiction
    exact fun w => z (fun i j q => w ⟨i,(r.2 T h).1 _ q,j,q⟩)
  have blank : 9*num R (Blank P) ≤ band D.length (cn D A x) := by
    have w := mask b r (Blank P) P (Nat.le_refl (cn D A x))
      (fun _ _ h _ _ j i _ p => iff_of_false (h i p) (j i p))
    exact Nat.le_trans (Nat.mul_le_mul_left _ w) (offset (maxMass _ _))
  have skip5 := skip b s r nd a c m n e (Nat.le_refl (t y))
    (fun z l p => isolated a f nd c big m l p)
  change 9*num R (Blank P) ≤ t y*band D.length 5 at skip5
  obtain ⟨p,q,w,_⟩ := costs D.length u
  rw [Mass.split R (Blank P)]
  rcases c.1 x m with j|⟨j,k⟩
  · rw [j] at blank
    by_cases small : t y=1
    · have h := branch 4 (by omega)
      rw [j] at h
      by_cases z : D.length%3=0
      · have t6 := skip b s r nd a c m n e (Nat.le_refl (t y))
          (k:=6) (fun z' l _ => by have := c.1 z' l; omega)
        change 9*num R (Blank P) ≤ t y*band D.length 6 at t6; rw [small] at t6; rw [if_pos z] at p; omega
      rw [if_neg z] at p; rw [small] at skip5; omega
    have h := branch 5 (by omega)
    rw [j] at h; omega
  · obtain ⟨i,l,z⟩ := w k
    rw [j] at blank
    by_cases one : t y=1
    · have h := branch 3 (by omega)
      rw [j] at h; rw [one] at skip5; omega
    by_cases two : t y=2
    · have h := branch 4 (by omega)
      rw [j] at h; rw [two] at skip5; omega
    have h := branch 5 (by omega)
    rw [j] at h; omega

theorem damage (a : Simple A) (s : Le A B) (nd : D.Nodup)
    (f : IsFam A D L) (u : D.length%3 ≠ 1) (c : Clean D B)
    (m : x ∈ D) (n : y ∈ D) (e : B x y) (ne : x ≠ y) (no : ¬A x y) :
    18*(9*L.length) ≤ rate D.length * K D.length := by
  let Q := fun z => Near B x z ∧ z ≠ x ∧ z ≠ y
  have l : 2 + num D Q ≤ cn D B x := by
    apply Nat.le_trans (Nat.add_le_add_right (cardList (D:=D) (P:=fun z => z=x ∨ z=y)
      (W:=[x,y]) (by simp [ne]) (by simp [m,n]) (by simp)) _)
    apply disj D
    · rintro i _ (rfl|rfl) h
      · exact h.2.1 rfl
      exact h.2.2 rfl
    · rintro _ _ (rfl|rfl)
      · exact .inl rfl
      exact .inr e
    exact fun _ _ h => h.1
  let P := fun S : V → Prop => ∃ z ∈ D, Q z ∧ S z
  have fix (S) (h : S ∈ L) (T) (k : T ∈ L) (r : P S ↔ P T) :
      ∀ z ∈ D, Near B x z → (S z ↔ T z) := by
    have cl : num D Q ≤ 1 := by have := c.1 x m; omega
    have agree (z) (mz : z ∈ D) (w : Q z) : S z ↔ T z := by
      constructor
      · intro b
        obtain ⟨i,t,v,j⟩ := r.mp ⟨z,mz,w,b⟩
        exact (uniq nd cl t v mz w) ▸ j
      intro b
      obtain ⟨i,t,v,j⟩ := r.mpr ⟨z,mz,w,b⟩
      exact (uniq nd cl t v mz w) ▸ j
    intro z t v
    by_cases p : Q z
    · exact agree z t p
    have dir (F I : V → Prop) (fm : F ∈ L) (im : I ∈ L)
        (ag : ∀ i ∈ D, Q i → (F i ↔ I i)) (zF : F z) : I z := by
      obtain ⟨i,mi,q,hi⟩ := hit a f t im
      rcases q with rfl|w
      · exact hi
      have wi : Q i := by
        refine ⟨(c.2 x m z t v i mi).mpr (.inr (s _ _ w)),?_,?_⟩
        · rintro rfl
          by_cases eq : z=i
          · subst z; exact a.loop _ w
          have := a.sym _ _ w
          by_cases zy : z=y
          · subst z; contradiction
          exact p ⟨v,eq,zy⟩
        · rintro rfl
          by_cases eq : z=i
          · subst z; exact a.loop _ w
          by_cases zx : z=x
          · subst z; contradiction
          exact p ⟨v,zx,eq⟩
      exact ((f.2 _ fm).2.1 _ _ zF ((ag i mi wi).mpr hi) w).elim
    exact ⟨dir _ _ h k agree,dir _ _ k h (fun i j w => (agree i j w).symm)⟩
  have cap := fun (W : (V → Prop) → Prop)
    (e : ∀ S ∈ L, W S → ∀ T ∈ L, W T → (P S ↔ P T)) =>
    Nat.le_trans (Nat.mul_le_mul_left 9 (mask a f W _ (Nat.le_refl (cn D B x))
      (fun S h i T k j => fix S h T k (e S h i T k j)))) (offset (maxMass _ _))
  have z := cap P (fun _ _ i _ _ j => iff_of_true i j)
  have w := cap (fun S => ¬P S) (fun _ _ i _ _ j => iff_of_false i j)
  obtain ⟨_,_,_,p,q⟩ := costs _ u
  rcases c.1 x m with i|⟨i,j⟩
  · rw [i] at z w; unfold band at p; rw [Mass.split L P]; omega
  have eq : num L (fun S => ¬P S) = L.length := by
    apply fullMass
    rintro S _ ⟨t,v,h,_⟩
    have := one v h; omega
  rw [eq,i] at w; have := q j; unfold band at this; omega

theorem unrestricted (a : Simple A) (b : Simple B) (s : Le A B) (nd : D.Nodup) :
    Locked.Limit A B (fun z => z ∈ D) (Locked.cap18 D.length) := by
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
  have i := total a f
  have j := total b r
  by_cases h : D.length%3=1
  · simp [Locked.cap18,h]; omega
  have w := unscale _ (show D.length ≠ 1 by omega)
  by_cases e : L=[]
  · rw [e] at eq; simp only [List.length_nil] at eq; simp only [Locked.cap18,if_neg h]; split <;> omega
  by_cases z : R=[]
  · rw [z] at eq; simp only [List.length_nil] at eq; simp only [Locked.cap18,if_neg h]; split <;> omega
  suffices q : 18*(9*L.length) ≤ rate D.length*K D.length ∨
      18*(9*R.length) ≤ rate D.length*K D.length ∨
      (9*(9*L.length) ≤ 8*K D.length ∧ 9*(9*R.length) ≤ 8*K D.length) by
    unfold Locked.cap18
    unfold rate at q
    by_cases hr : D.length%3=0 <;> simp [hr,h] at q ⊢ <;> omega
  by_cases t : 8*K D.length < 9*(9*L.length)
  · right; left
    obtain ⟨S,m⟩ := List.exists_mem_of_ne_nil _ z
    have v := r.2 S m
    have exist : ∃ x ∈ D, Blank (Near A x) S := by
      apply Classical.byContradiction
      intro no
      apply (mem.mp m).2
      refine ⟨v.1,fun x y i j p => v.2.1 x y i j (s x y p),?_⟩
      intro x mx
      apply Classical.byContradiction
      intro q
      apply no
      refine ⟨x,mx,?_⟩
      rintro y (rfl|p) sy
      · exact q (.inl sy)
      exact q (.inr ⟨y,sy,p⟩)
    obtain ⟨x,mx,p⟩ := exist
    exact missed a b s nd f r h t mx ⟨S,m,p⟩
  by_cases p : 8*K D.length < 9*(9*R.length)
  · left
    obtain ⟨S,m⟩ := List.exists_mem_of_ne_nil _ e
    have v := f.2 S m
    have exist : ∃ x y, S x ∧ S y ∧ B x y := by
      apply Classical.byContradiction
      intro no
      apply ok S (mem.mp m).1
      refine iff_of_true v ⟨v.1,fun x y t u w => no ⟨x,y,t,u,w⟩,?_⟩
      intro x q
      rcases v.2.2 x q with l|⟨y,m,u⟩
      · exact .inl l
      exact .inr ⟨y,m,s _ _ u⟩
    obtain ⟨x,y,mx,my,u⟩ := exist
    exact damage a s nd f h (rigid b nd r h p) (v.1 x mx) (v.1 y my) u
      (by rintro rfl; exact b.loop _ u) (v.2.1 _ _ mx my)
  exact .inr (.inr ⟨by omega,by omega⟩)

#print axioms unrestricted
end Atoms
