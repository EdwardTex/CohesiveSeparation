import FrozenBound
open Pivot FivePoint MoonBound Mass RigidMIS FrozenBound
open scoped Classical
namespace PathBound
variable {V : Type} {A B : Graph V} {D : List V} {L R : Family V} {x y z w u v : V}

theorem costs (n : Nat) (h : 6 ≤ n) :
    3*g (n-3) = g n ∧ 3*g (n-1) ≤ 3*g n ∧
    3*(g (n-1)+2*g (n-3)+g (n-4)) ≤ 5*g n ∧
    6*(g (n-2)+g (n-3)) ≤ 5*g n ∧
    6*(2*g (n-3)+g (n-5)) ≤ 5*g n ∧
    3*(8*g (n-6)+4*g (n-5)+g (n-6)) ≤ 5*g n ∧
    3*(g (n-1)+g (n-2)+g (n-3)) ≤ 5*g n ∧
    3*g (n-2) ≤ 2*g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h9 : 9 ≤ n
    case neg =>
      have : n=6 ∨ n=7 ∨ n=8 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h9
    match m with
    | 0 | 1 | 2 => decide
    | k+3 =>
      have t := ih (9+k) (by omega) (by omega)
      have e (d : Nat) (l : d ≤ 6) : g (9+(k+3)-d) = 3*g (9+k-d) := by
        rw [show 9+(k+3)-d=9+k-d+3 by omega,plus _ (by omega)]
      rw [e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),
          e 5 (by decide),e 6 (by decide),←Nat.add_assoc,plus _ (by omega)]
      omega

def Row (D : List V) (A : Graph V) (x : V) (W : List V) :=
  ∀ z ∈ D, Near A x z ↔ z ∈ W
theorem row (W : List V) (nd : W.Nodup) (sub : W ⊆ D)
    (p : ∀ z ∈ W, Near A x z) (l : cn D A x ≤ W.length) : Row D A x W := by
  intro z m
  refine ⟨fun e => ?_,p z⟩
  apply Classical.byContradiction; intro q
  have t := cardList (W:=z::W) (D:=D) (P:=Near A x) (List.nodup_cons.mpr ⟨q,nd⟩)
    (by simp [List.cons_subset,m,sub]) (by simpa using And.intro e p)
  rw [List.length_cons] at t; unfold cn at l; omega

theorem choose (a : Simple A) (f : IsFam A D L) (m : x ∈ D) (r : Row D A x [x,y,z])
    {S : V → Prop} (s : S ∈ L) : S x ∨ S y ∨ S z := by
  obtain ⟨w,l,t,p⟩ := hit a f m s
  have := (r _ l).mp t
  simp at this; rcases this with rfl|rfl|rfl <;> simp [p]

theorem fixedList (a : Simple A) (f : IsFam A D L) (P : (V → Prop) → Prop)
    (W : List V) (nd : W.Nodup) (sub : W ⊆ D)
    (fix : ∀ S ∈ L, P S → ∀ T ∈ L, P T → ∀ z ∈ W, S z ↔ T z) :
    num L P ≤ g (D.length-W.length) :=
  mask a f P (fun z => z ∈ W) (cardList nd sub (fun _ v => v))
    fun S s p T t q z _ u => fix S s p T t q z u

theorem tri (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (f : IsFam A D L)
    (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D)
    (xy : B x y) (xz : B x z) (yz : B y z) (no : ¬A x z)
    (low : ∀ i ∈ D, cn D B i ≤ 3) : L.length ≤ 2*g (D.length-3) := by
  have i : x ≠ y := by rintro rfl; exact b.loop _ xy
  have j : x ≠ z := by rintro rfl; exact b.loop _ xz
  have k : y ≠ z := by rintro rfl; exact b.loop _ yz
  have r := row (D:=D) (A:=B) (x:=x) [x,y,z] (by simp [i,j,k])
    (by simp [List.cons_subset,mx,my,mz]) (by simp [Near,xy,xz]) (low x mx)
  have t := row (D:=D) (A:=B) (x:=z) [z,y,x] (by simp [Ne.symm i,Ne.symm j,Ne.symm k])
    (by simp [List.cons_subset,mx,my,mz]) (by simp [Near,b.sym _ _ xz,b.sym _ _ yz]) (low z mz)
  have c (S) (m : S ∈ L) : (S x ↔ ¬(S y ∧ A x y)) ∧ (S z ↔ ¬(S y ∧ A z y)) := by
    have d (u v : V) (mu : u ∈ D) (h : Row D B u [u,y,v]) (n : ¬A u v) :
        S u ↔ ¬(S y ∧ A u y) := by
      refine ⟨fun w q => (f.2 S m).2.1 _ _ w q.1 q.2, fun w => ?_⟩
      rcases (f.2 S m).2.2 _ mu with p|⟨l,p,e⟩
      · exact p
      have l' := (h l ((f.2 S m).1 _ p)).mp (.inr (s _ _ e))
      simp at l'; rcases l' with rfl|rfl|rfl
      · exact p
      · exact (w ⟨p,e⟩).elim
      exact (n e).elim
    exact ⟨d x z mx r no,d z x mz t (fun e => no (a.sym _ _ e))⟩
  have w (P : (V → Prop) → Prop) (h : ∀ S T, P S → P T → (S y ↔ T y)) :
      num L P ≤ g (D.length-3) := by
    apply fixedList a f P [x,y,z] (by simp [i,j,k]) (by simp [List.cons_subset,mx,my,mz])
    intro S m p T n q
    simp only [List.forall_mem_cons]
    rw [(c _ m).1,(c _ n).1,(c _ m).2,(c _ n).2,h _ _ p q]
    simp
  rw [Mass.split L (fun S => S y)]
  have := w (fun S => S y) (fun _ _ p q => iff_of_true p q)
  have := w (fun S => ¬S y) (fun _ _ p q => iff_of_false p q)
  omega

theorem singletonHit (a : Simple A) (f : IsFam A D L) (nd : D.Nodup)
    (mx : x ∈ D) (k : cn D A x ≤ 1) : ∀ S ∈ L, S x := by
  intro S m; obtain ⟨y,n,p,q⟩ := hit a f mx m
  have w : y=x := uniq nd k n p mx (.inl rfl)
  exact w ▸ q

theorem leafCap (a : Simple A) (f : IsFam A D L) (nd : D.Nodup)
    (mx : x ∈ D) (my : y ∈ D) (xy : A x y) (l : cn D A x ≤ 2)
    (h : 3 ≤ cn D A y) : L.length ≤ g (D.length-2)+g (D.length-3) := by
  have i : x ≠ y := by rintro rfl; exact a.loop _ xy
  have r := row (D:=D) (A:=A) (x:=x) [x,y] (by simp [i])
    (by simp [List.cons_subset,mx,my]) (by simp [Near,xy]) l
  have c : 2 ≤ cn D A x := cardList (W:=[x,y]) (by simp [i])
    (by simp [List.cons_subset,mx,my]) (by simp [Near,xy])
  have w := splitAt a f nd mx my (.inr xy) (k:=2)
    (by
      intro z m p; have := (r z m).mp p; simp at this
      rcases this with rfl|rfl <;> omega)
    (Nat.le_trans h (mono D (fun _ _ p => Or.inl p)))
  rw [show cn D A x-1=1 by omega,Nat.one_mul] at w; exact w

theorem noIso (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (f : IsFam A D L) (r : IsFam B D R) (n : 6 ≤ D.length)
    (bad : 5*g D.length < 3*(L.length+R.length))
    (low : ∀ i ∈ D, cn D B i ≤ 3)
    (mx : x ∈ D) (mz : z ∈ D) (xz : B x z) : 2 ≤ cn D A x := by
  have i : x ≠ z := by rintro rfl; exact b.loop _ xz
  have l : 2 ≤ cn D B x := cardList (W:=[x,z]) (by simp [i])
    (by simp [List.cons_subset,mx,mz]) (by simp [Near,xz])
  have q : 2 ≤ cn D B z := cardList (W:=[z,x]) (by simp [Ne.symm i])
    (by simp [List.cons_subset,mx,mz]) (by simp [Near,b.sym _ _ xz])
  have ar := costs _ n
  have tot := total b r
  apply Classical.byContradiction; intro small
  have h := singletonHit a f nd mx (by omega)
  have t := Mass.take a f (self A mx)
  rw [fullMass _ h] at t
  have no : ¬A x z := by
    intro e
    have : 2 ≤ cn D A x := cardList (W:=[x,z]) (by simp [i])
      (by simp [List.cons_subset,mx,mz]) (by simp [Near,e])
    omega
  have tr (y : V) (my : y ∈ D) (xy : B x y) (yz : B y z) : False := by
    have := tri a b s f mx my mz xy xz yz no low; omega
  by_cases u : cn D B x ≤ 2
  · by_cases v : 3 ≤ cn D B z
    · have := leafCap b r nd mx mz xz u v; omega
    have m := row (D:=D) (A:=B) (x:=z) [z,x] (by simp [Ne.symm i])
      (by simp [List.cons_subset,mx,mz]) (by simp [Near,b.sym _ _ xz]) (by simp; omega)
    have j : cn D A z ≤ 1 := by
      apply solo nd (x:=z)
      intro w e p
      have := (m _ e).mp (Atoms.inc s p)
      simp at this
      rcases this with e|rfl
      · exact e
      exact p.elim Eq.symm (fun g => (no (a.sym _ _ g)).elim)
    have k := singletonHit a f nd mz j
    have := fixedList a f (fun _ => True) [x,z] (by simp [i]) (by simp [List.cons_subset,mx,mz])
      (by intro S m _ T u _; simp [h S m,h T u,k S m,k T u])
    rw [fullMass _ (by simp)] at this
    change L.length ≤ g (D.length-2) at this; omega
  have p (y : V) (my : y ∈ D) (e : Near B x y) : 3 ≤ cn D B y := by
    rcases e with rfl|e
    · omega
    by_cases w : cn D B y ≤ 2
    · have := leafCap b r nd my mx (b.sym _ _ e) w (by omega); omega
    omega
  have j := p z mz (.inr xz)
  have ext : ∃ y ∈ D, Near B x y ∧ y ≠ x ∧ y ≠ z := by
    apply Classical.byContradiction; intro h'
    have v : cn D B x ≤ num D (fun y => y=x)+num D (fun y => y=z) :=
      union D fun y my e => by
        by_cases k : y=x
        · exact .inl k
        exact .inr (Classical.byContradiction fun u => h' ⟨y,my,e,k,u⟩)
    have o := solo (P:=fun y => y=x) nd (x:=x) (fun _ _ k => k)
    have o' := solo (P:=fun y => y=z) nd (x:=z) (fun _ _ k => k)
    omega
  obtain ⟨y,my,e,d,f'⟩ := ext
  have ne : ¬Near B z y := by
    rintro (rfl|e')
    · contradiction
    exact tr y my (e.resolve_left (Ne.symm d)) (b.sym _ _ e')
  have e' : cn D B z + 1 ≤ num D (fun w => Near B z w ∨ Near B x w) :=
    strict my (.inr e) ne (fun _ _ t => .inl t)
  have w := splitAt b r nd mx mz (.inr xz) p (j:=4) (by omega)
  rw [show cn D B x-1=2 by have := low x mx; omega] at w; omega

theorem threePairs (a : Simple A) (f : IsFam A D L) (mx : x ∈ D) (mz : z ∈ D)
    (mw : w ∈ D) (nd : [x,y,z,u,w,v].Nodup) (sub : [x,y,z,u,w,v] ⊆ D)
    (xy : A x y) (zu : A z u) (wv : A w v)
    (rx : Row D A x [x,y]) (rz : Row D A z [z,u]) (rw' : Row D A w [w,v]) :
    L.length ≤ 8*g (D.length-6) := by
  have iff' (i j : V) (m : i ∈ D) (e : A i j) (r : Row D A i [i,j])
      (S) (s : S ∈ L) : S i ↔ ¬S j := by
    refine ⟨fun h k => (f.2 S s).2.1 _ _ h k e,fun k => ?_⟩
    obtain ⟨l,u,p,q⟩ := hit a f m s
    have := (r l u).mp p; simp at this
    rcases this with rfl|rfl
    · exact q
    contradiction
  have step (P : (V → Prop) → Prop) (i : V) :
      num L P ≤ num L (fun S => P S ∧ S i)+num L (fun S => P S ∧ ¬S i) :=
    union L (fun S _ p => by by_cases h : S i <;> simp [h,p])
  have single (p q r : Prop) :
      num L (fun S => ((True ∧ (S y ↔ p)) ∧ (S u ↔ q)) ∧ (S v ↔ r)) ≤ g (D.length-6) := by
    apply fixedList a f _ _ nd sub
    intro S m i T n j
    simp only [List.forall_mem_cons,iff' _ _ mx xy rx _ m,iff' _ _ mx xy rx _ n,
      iff' _ _ mz zu rz _ m,iff' _ _ mz zu rz _ n,iff' _ _ mw wv rw' _ m,iff' _ _ mw wv rw' _ n]
    simp [i.1.1.2,j.1.1.2,i.1.2,j.1.2,i.2,j.2]
  have two (p q : Prop) :
      num L (fun S => (True ∧ (S y ↔ p)) ∧ (S u ↔ q)) ≤ 2*g (D.length-6) := by
    have i := single p q True
    have j := single p q False
    have t := step (fun S => (True ∧ (S y ↔ p)) ∧ (S u ↔ q)) v
    simp only [iff_true,iff_false] at i j; omega
  have four (p : Prop) : num L (fun S => True ∧ (S y ↔ p)) ≤ 4*g (D.length-6) := by
    have i := two p True
    have j := two p False
    have t := step (fun S => True ∧ (S y ↔ p)) u
    simp only [iff_true,iff_false] at i j; omega
  have i := four True
  have j := four False
  have t := step (fun _ => True) y
  rw [fullMass _ (by simp)] at t
  simp only [iff_true,iff_false] at i j; omega

theorem path (b : Simple B) (r : IsFam B D R)
    (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D) (mu : u ∈ D)
    (nd : [x,y,z,u,w].Nodup) (xy : B x y) (xz : B x z) (yw : B y w) (zu : B z u)
    (low : ∀ i ∈ D, cn D B i ≤ 3) :
    R.length ≤ 2*g (D.length-3)+g (D.length-5) ∧
    (∀ v ∈ D, [x,y,z,u,w,v].Nodup → B w v → R.length ≤ 4*g (D.length-5)+g (D.length-6)) := by
  simp at nd
  have rx := row (D:=D) (A:=B) (x:=x) [x,y,z] (by simp; grind)
    (by simp [List.cons_subset,mx,my,mz]) (by simp [Near,xy,xz]) (low x mx)
  have ry := row (D:=D) (A:=B) (x:=y) [y,x,w] (by simp; grind)
    (by simp [List.cons_subset,mx,my,mw]) (by simp [Near,b.sym _ _ xy,yw]) (low y my)
  have rz := row (D:=D) (A:=B) (x:=z) [z,x,u] (by simp; grind)
    (by simp [List.cons_subset,mx,mz,mu]) (by simp [Near,b.sym _ _ xz,zu]) (low z mz)
  let P := fun S : V → Prop => ¬S x ∧ ¬S y
  have p (S) (m : S ∈ R) (h : P S) : S z ∧ S w ∧ ¬S u := by
    have i := ((choose b r mx rx m).resolve_left h.1).resolve_left h.2
    exact ⟨i,((choose b r my ry m).resolve_left h.2).resolve_left h.1,
      fun j => (r.2 S m).2.1 _ _ i j zu⟩
  have sum : R.length ≤ num R (fun S => S x)+num R (fun S => S y)+num R P := by
    have i := union (P:=fun S : V → Prop => ¬S x) (Q:=fun S => S y) (R:=P) R
      (fun S _ t => by by_cases h : S y <;> simp [P,h,t])
    rw [Mass.split R (fun S => S x)]; omega
  constructor
  · have l : 3 ≤ cn D B x := cardList (W:=[x,y,z]) (by simp; grind)
      (by simp [List.cons_subset,mx,my,mz]) (by simp [Near,xy,xz])
    have j : 3 ≤ cn D B y := cardList (W:=[y,x,w]) (by simp; grind)
      (by simp [List.cons_subset,mx,my,mw]) (by simp [Near,b.sym _ _ xy,yw])
    have k : num R P ≤ g (D.length-5) := by
      apply fixedList b r _ [x,y,z,u,w] (by simpa using nd) (by simp [List.cons_subset,mx,my,mz,mu,mw])
      intro S m h T n i
      simp [h.1,h.2,i.1,i.2,(p S m h).1,(p S m h).2.1,(p S m h).2.2,
        (p T n i).1,(p T n i).2.1,(p T n i).2.2]
    have := Mass.take b r l; have := Mass.take b r j; omega
  intro v mv d wv
  have k : num R P ≤ g (D.length-6) := by
    apply fixedList b r _ _ d (by simp [List.cons_subset,mx,my,mz,mu,mw,mv])
    intro S m h T n i
    have s : ¬S v := fun a => (r.2 S m).2.1 _ _ (p S m h).2.1 a wv
    have t : ¬T v := fun a => (r.2 T n).2.1 _ _ (p T n i).2.1 a wv
    simp [h.1,h.2,i.1,i.2,(p S m h).1,(p S m h).2.1,(p S m h).2.2,
      (p T n i).1,(p T n i).2.1,(p T n i).2.2,s,t]
  have side (i j l o a : V) (mi : i ∈ D) (mj : j ∈ D) (ml : l ∈ D) (mo : o ∈ D) (ma : a ∈ D)
      (d : [i,j,l,o,a].Nodup) (ij : B i j) (il : B i l) (jo : B j o) (oa : B o a) :
      num R (fun S => S i) ≤ 2*g (D.length-5) := by
    have ro := row (D:=D) (A:=B) (x:=o) [o,j,a] (by simp at d ⊢; grind)
      (by simp [List.cons_subset,mo,mj,ma]) (by simp [Near,b.sym _ _ jo,oa]) (low o mo)
    have t (S) (m : S ∈ R) (h : S i) :
        ¬S j ∧ ¬S l ∧ (S a ↔ ¬S o) := by
      have n : ¬S j := fun p => (r.2 S m).2.1 _ _ h p ij
      exact ⟨n,fun p => (r.2 S m).2.1 _ _ h p il,
        fun p q => (r.2 S m).2.1 _ _ q p oa,
        fun q => ((choose b r mo ro m).resolve_left q).resolve_left n⟩
    have j' (P : (V → Prop) → Prop) (h : ∀ S, P S → S i)
        (e : ∀ S T, P S → P T → (S o ↔ T o)) : num R P ≤ g (D.length-5) := by
      apply fixedList b r _ _ d (by simp [List.cons_subset,mi,mj,ml,mo,ma])
      intro S m p T n q
      obtain ⟨c,f,g⟩ := t S m (h S p)
      obtain ⟨c',f',g'⟩ := t T n (h T q)
      simp [h S p,h T q,c,c',f,f',g,g',e _ _ p q]
    have l' := j' (fun S => S i ∧ S o) (fun _ h => h.1) (fun _ _ p q => iff_of_true p.2 q.2)
    have r' := j' (fun S => S i ∧ ¬S o) (fun _ h => h.1) (fun _ _ p q => iff_of_false p.2 q.2)
    rw [Nat.two_mul]; exact Nat.le_trans (union R (by
      intro S _ h; by_cases p : S o <;> simp [p,h])) (Nat.add_le_add l' r')
  have t := side x y z w v mx my mz mw mv (by simp at d ⊢; grind) xy xz yw wv
  have q := side y x w z u my mx mw mz mu (by simp; grind) (b.sym _ _ xy) yw xz zu
  omega

theorem extendLeaf (a : Simple A) (nd : D.Nodup) (mx : x ∈ D)
    (e : ¬A x y) (l : 2 ≤ cn D A x) : ∃ z ∈ D, A x z ∧ z ≠ y := by
  apply Classical.byContradiction; intro p
  have : cn D A x ≤ 1 := by
    apply solo nd (x:=x)
    intro z m h; rcases h with rfl|t
    · rfl
    exact (p ⟨z,m,t,by rintro rfl; contradiction⟩).elim
  omega

set_option maxHeartbeats 1200000 in
theorem lowDegree (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (n : 6 ≤ D.length) (low : ∀ i ∈ D, cn D B i ≤ 3) : Goal D A B := by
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
  have tot := total a f; have tot' := total b r
  apply Classical.byContradiction
  intro h
  have bad : 5*g D.length < 3*(L.length+R.length) := by omega
  obtain ⟨S,m⟩ := List.exists_mem_of_ne_nil R (by intro e; rw [e] at bad; simp at bad; omega)
  have t := r.2 S m
  have exist : ∃ x ∈ D, Atoms.Blank (Near A x) S := by
    apply Classical.byContradiction
    intro no
    apply (mem.mp m).2
    refine ⟨t.1,fun x y i j p => t.2.1 x y i j (s x y p),?_⟩
    intro x mx
    apply Classical.byContradiction; intro q
    apply no
    refine ⟨x,mx,?_⟩
    rintro y (rfl|p) sy
    · exact q (.inl sy)
    exact q (.inr ⟨y,sy,p⟩)
  obtain ⟨x,mx,blank⟩ := exist
  have nx := blank x (.inl rfl)
  obtain ⟨z,sz,xz⟩ := (t.2.2 x mx).resolve_left nx
  have mz := t.1 z sz
  have iz : x ≠ z := by rintro rfl; exact b.loop _ xz
  have miss : ¬A x z := fun e => blank z (.inr e) sz
  have ni := fun {i j} (p : i ∈ D) (q : j ∈ D) (e : B i j) =>
    noIso a b s nd f r n bad low p q e
  obtain ⟨y,my,ay,iy⟩ := extendLeaf a nd mx miss (ni mx mz xz)
  have xy := s _ _ ay
  have ix : x ≠ y := by rintro rfl; exact b.loop _ xy
  have ar := costs _ n
  have no : ¬B y z := by
    intro e; have := tri a b s f mx my mz xy xz e miss low; omega
  have ny := blank y (.inr ay)
  obtain ⟨w,sw,yw⟩ := (t.2.2 y my).resolve_left ny
  have mw := t.1 w sw
  have wx : w ≠ x := by rintro rfl; contradiction
  have wy : w ≠ y := by rintro rfl; contradiction
  have wz : w ≠ z := by rintro rfl; contradiction
  have zw : ¬B z w := t.2.1 _ _ sz sw
  have mr : ¬A z x := fun p => miss (a.sym _ _ p)
  obtain ⟨u,mu,au,ux⟩ := extendLeaf a nd mz mr (ni mz mx (b.sym _ _ xz))
  have zu := s _ _ au
  have uy : u ≠ y := by rintro rfl; exact no (b.sym _ _ zu)
  have uz : u ≠ z := by rintro rfl; exact b.loop _ zu
  have uw : u ≠ w := by rintro rfl; contradiction
  have d : [x,y,z,u,w].Nodup := by simp; grind
  have j := path b r mx my mz mw mu d xy xz yw zu low
  have leaf (i j : V) (mi : i ∈ D) (mj : j ∈ D) (ij : A i j)
      (k : cn D A i ≤ 2) : cn D A j ≤ 2 := by
    by_cases h : 3 ≤ cn D A j
    · have := leafCap a f nd mi mj ij k h; omega
    omega
  have lt (i j : V) (mi : i ∈ D) (mj : j ∈ D) (ij : B i j) (no : ¬A i j) :
      cn D A i ≤ 2 := by
    have q : i ≠ j := by rintro rfl; exact b.loop _ ij
    have : cn D A i + 1 ≤ cn D B i := strict mj (.inr ij)
      (fun e => e.elim q no) (fun _ _ p => Atoms.inc s p)
    have := low i mi; omega
  have lx := lt _ _ mx mz xz miss
  have lz := lt _ _ mz mx (b.sym _ _ xz) mr
  have ly := leaf _ _ mx my ay lx
  have lu := leaf _ _ mz mu au lz
  have r2 (i j : V) (mi : i ∈ D) (mj : j ∈ D) (ij : A i j) (k : cn D A i ≤ 2) :
      Row D A i [i,j] := by
    have q : i ≠ j := by rintro rfl; exact a.loop _ ij
    exact row _ (by simp [q]) (by simp [List.cons_subset,mi,mj]) (by simp [Near,ij]) k
  have nw : ¬A w y := by
    intro e
    have := (r2 _ _ my mx (a.sym _ _ ay) ly w mw).mp (.inr (a.sym _ _ e))
    simp [wy,wx] at this
  obtain ⟨v,mv,av,vy⟩ := extendLeaf a nd mw nw (ni mw my (b.sym _ _ yw))
  have wv := s _ _ av
  have lw := lt _ _ mw my (b.sym _ _ yw) nw
  have vw : v ≠ w := by rintro rfl; exact b.loop _ wv
  have vz : v ≠ z := by rintro rfl; exact zw (b.sym _ _ wv)
  have vx : v ≠ x := by
    rintro rfl
    have := (r2 _ _ mx my ay lx w mw).mp (.inr (a.sym _ _ av))
    simp [wy,wx] at this
  have vu : v ≠ u := by
    rintro rfl
    have := (r2 _ _ mu mz (a.sym _ _ au) lu w mw).mp (.inr (a.sym _ _ av))
    simp at this; grind
  have d' : [x,y,z,u,w,v].Nodup := by simp at d ⊢; grind
  have j' := j.2 v mv d' wv
  have c := threePairs a f mx mz mw d' (by simp [List.cons_subset,mx,my,mz,mu,mw,mv])
    ay au av (r2 _ _ mx my ay lx) (r2 _ _ mz mu au lz) (r2 _ _ mw mv av lw)
  omega

#print axioms lowDegree
end PathBound
