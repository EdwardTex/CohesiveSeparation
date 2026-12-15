import PathBound
open Pivot FivePoint MoonBound Mass RigidMIS FrozenBound PathBound
open scoped Classical
namespace Heavy
variable {V : Type} {A B : Graph V} {D : List V} {L : Family V} {x y z w u v : V}

theorem cost (n : Nat) (h : 10 ≤ n) :
    6*(g (n-2)+g (n-4)) ≤ 5*g n ∧ 6*(g (n-3)+2*g (n-4)) ≤ 5*g n ∧
    6*(2*g (n-4)+2*g (n-5)) ≤ 5*g n ∧ 6*(2*g (n-4)+3*g (n-6)) ≤ 5*g n ∧
    9*g (n-6) = g n ∧ 4*g (n-7) ≤ 3*g (n-6) ∧
    2*g (n-8) ≤ g (n-6) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    match k with
    | 0 | 1 | 2 => decide
    | k+3 =>
      have t := ih (10+k) (by omega) (by omega)
      have e (d : Nat) (l : d ≤ 8) : g (10+(k+3)-d) = 3*g (10+k-d) := by
        rw [show 10+(k+3)-d=10+k-d+3 by omega,plus _ (by omega)]
      rw [e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide),
          e 6 (by decide),e 7 (by decide),e 8 (by decide),←Nat.add_assoc,plus _ (by omega)]
      omega

def HeavyAt (D : List V) (A : Graph V) := ∀ x ∈ D, cn D A x ≤ 4
def Big (D : List V) (L : Family V) := 5*g D.length < 6*L.length
theorem ne (a : Simple A) (e : A x y) : x ≠ y := by rintro rfl; exact a.loop _ e

theorem get3 (nd : D.Nodup) (mx : x ∈ D) (c : cn D A x = 4) :
    ∃ y ∈ D, ∃ z ∈ D, ∃ w ∈ D, [x,y,z,w].Nodup ∧ A x y ∧ A x z ∧ A x w := by
  let P := fun i => Near A x i ∧ i ≠ x
  have l : num D P = 3 := by
    have e := union (P:=Near A x) (Q:=P) (R:=fun i => i=x) D
      (fun i _ h => by by_cases q : i=x <;> simp [P,q,h])
    have u := strict (P:=P) mx (show Near A x x from .inl rfl) (by simp [P]) (fun _ _ p => p.1)
    unfold cn at c
    have k := solo (P:=fun i => i=x) nd (x:=x) (fun _ _ p => p)
    omega
  have p : (inside D P).Nodup := nd.sublist List.filter_sublist
  unfold num at l
  obtain ⟨y,z,w,e⟩ : ∃ y z w, inside D P = [y,z,w] := by
    match h : inside D P with
    | [y,z,w] => exact ⟨y,z,w,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => rw [h] at l; simp at l
  have t (i) (m : i ∈ [y,z,w]) : i ∈ D ∧ x ≠ i ∧ A x i := by
    rw [←e] at m
    obtain ⟨u,g,h⟩ := mem.mp m
    exact ⟨u,Ne.symm h,g.resolve_left (Ne.symm h)⟩
  obtain ⟨my,i,q⟩ := t y (by simp)
  obtain ⟨mz,j,r⟩ := t z (by simp)
  obtain ⟨mw,k,s⟩ := t w (by simp)
  rw [e] at p
  exact ⟨y,my,z,mz,w,mw, List.nodup_cons.mpr ⟨by simp [i,j,k],p⟩,q,r,s⟩

theorem cover3 {P Q R : (V → Prop) → Prop} (h : ∀ S ∈ L, P S ∨ Q S ∨ R S) :
    L.length ≤ num L P + num L Q + num L R := by
  have t := union (P:=fun _ => True) (Q:=fun S => P S ∨ Q S) (R:=R) L (by
    intro S m _; exact or_assoc.mpr (h S m))
  rw [fullMass _ (by simp)] at t
  have u := union (P:=fun S => P S ∨ Q S) (Q:=P) (R:=Q) L (fun _ _ e => e)
  omega

theorem skipOne (a : Simple A) (f : IsFam A D L) (mx : x ∈ D)
    (e : ¬Near A y x) {k : Nat} (hy : k ≤ cn D A y) :
    num L (fun S => S y ∧ ¬S x) ≤ g (D.length-(k+1)) := by
  have s : cn D A y+1 ≤ num D (fun i => Near A y i ∨ i=x) :=
    strict mx (.inr rfl) e (fun _ _ p => .inl p)
  apply mask a f _ _ (Nat.le_trans (Nat.succ_le_succ hy) s)
  intro S m p T n q i _ t
  rcases t with u|rfl
  · exact (sel f m p.1 u).trans (sel f n q.1 u).symm
  exact iff_of_false p.2 q.2

theorem pair (a : Simple A) (f : IsFam A D L) (nd : D.Nodup)
    (n : 10 ≤ D.length) (big : Big D L) (low : HeavyAt D A)
    (mx : x ∈ D) (my : y ∈ D) (xy : A x y) (cx : cn D A x = 4)
    (cy : cn D A y < 4) :
    ∃ z ∈ D, A x z ∧ A y z ∧ cn D A z < 4 ∧ Row D A y [y,x,z] := by
  have ar := cost _ n
  have ap := PathBound.costs D.length (by omega)
  unfold Big at big
  have i := ne a xy
  have t : 3 ≤ cn D A y := by
    by_cases p : cn D A y ≤ 2
    · have w := leafCap a f nd my mx (a.sym _ _ xy) p (by omega)
      omega
    omega
  have exist : ∃ z ∈ D, A y z ∧ z ≠ x := by
    apply Classical.byContradiction; intro h
    have u : cn D A y ≤ num D (fun z => z=y)+num D (fun z => z=x) :=
      union D (by
        intro z m p; rcases p with rfl|p
        · exact .inl rfl
        exact .inr (Classical.byContradiction fun q => h ⟨z,m,p,q⟩))
    have := solo (P:=fun z => z=y) nd (x:=y) (fun _ _ h => h)
    have := solo (P:=fun z => z=x) nd (x:=x) (fun _ _ h => h)
    omega
  obtain ⟨z,mz,yz,j⟩ := exist
  have k := ne a yz
  have r := row (D:=D) (A:=A) (x:=y) [y,x,z] (by simp [Ne.symm i,k,Ne.symm j])
    (by simp [List.cons_subset,my,mx,mz]) (by simp [Near,a.sym _ _ xy,yz]) (by simp; omega)
  have l : 3 ≤ cn D A z := by
    by_cases p : cn D A z ≤ 2
    · have w := leafCap a f nd mz my (a.sym _ _ yz) p t; omega
    omega
  have u := Mass.take a f (x:=x) (k:=4) (by omega)
  have v := Mass.take a f t
  have d : cn D A z < 4 := by
    by_cases p : 4 ≤ cn D A z
    · have w := Mass.take a f p
      have := cover3 (P:=fun S => S y) (Q:=fun S => S x) (R:=fun S => S z)
        (fun _ m => choose a f my r m)
      omega
    omega
  refine ⟨z,mz,?_,yz,d,r⟩
  apply Classical.byContradiction; intro p
  have w := skipOne a f mx (show ¬Near A z x from fun e =>
    e.elim j (fun h => p (a.sym _ _ h))) l
  have := cover3 (P:=fun S => S y) (Q:=fun S => S x) (R:=fun S => S z ∧ ¬S x)
    (L:=L) (by
      intro S m; by_cases h : S x
      · exact .inr (.inl h)
      simpa [h] using choose a f my r m)
  change _ ≤ g (D.length-4) at w
  omega

theorem row4 (low : HeavyAt D A) (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (d : [x,y,z,w].Nodup) (i : A x y) (j : A x z) (k : A x w) :
    Row D A x [x,y,z,w] :=
  row _ d (by simp [List.cons_subset,mx,my,mz,mw]) (by simp [Near,i,j,k]) (low x mx)

theorem extra (nd : D.Nodup) (c : cn D A x = 4) (W : List V) (l : W.length = 3) :
    ∃ i ∈ D, Near A x i ∧ i ∉ W := by
  apply Classical.byContradiction; intro h
  have t : inside D (Near A x) ⊆ W := by
    intro z m
    exact Classical.byContradiction fun q => h ⟨z,(mem.mp m).1,(mem.mp m).2,q⟩
  have p := cardList (nd.sublist List.filter_sublist) t (P:=fun _ => True) (by simp)
  rw [fullMass _ (by simp)] at p; change cn D A x ≤ W.length at p; omega

theorem wedge (a : Simple A) (f : IsFam A D L) (n : 10 ≤ D.length) (big : Big D L)
    (mx : x ∈ D) (my : y ∈ D) (ry : Row D A x [x,y,z,w])
    (cx : cn D A x = 4) (cy : cn D A y = 4) (cz : cn D A z = 4) (cw : cn D A w = 4)
    (p : ¬Near A z y) (q : ¬Near A w y) : False := by
  have ar := cost _ n; unfold Big at big
  have tx := Mass.take a f (Nat.le_of_eq cx.symm); have ty := Mass.take a f (Nat.le_of_eq cy.symm)
  have tz := skipOne a f my p (Nat.le_of_eq cz.symm); have tw := skipOne a f my q (Nat.le_of_eq cw.symm)
  change _ ≤ g (D.length-5) at tz tw
  have c := cover3 (P:=fun S => S x) (Q:=fun S => S y)
    (R:=fun S => (S z ∧ ¬S y) ∨ (S w ∧ ¬S y)) (L:=L) (by
      intro S m
      obtain ⟨i,l,e,h⟩ := hit a f mx m
      have := (ry _ l).mp e; simp at this; grind)
  have t := union (P:=fun S => (S z ∧ ¬S y) ∨ (S w ∧ ¬S y))
    (Q:=fun S => S z ∧ ¬S y) (R:=fun S => S w ∧ ¬S y) L (fun _ _ t => t)
  omega

set_option maxHeartbeats 600000 in
theorem diamond (a : Simple A) (f : IsFam A D L) (nd : D.Nodup) (n : 10 ≤ D.length)
    (big : Big D L) (low : HeavyAt D A)
    (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (d : [x,y,z,w].Nodup) (xy : A x y) (xz : A x z) (xw : A x w)
    (yw : A y w) (zw : A z w) (no : ¬A y z)
    (cx : cn D A x = 4) (cy : cn D A y = 4) (cz : cn D A z = 4) (cw : cn D A w = 4) :
    False := by
  have rx := row4 low mx my mz mw d xy xz xw
  simp at d
  obtain ⟨u,mu,gu,hu⟩ := extra nd cy [y,x,w] rfl
  obtain ⟨v,mv,gv,hv⟩ := extra nd cz [z,x,w] rfl
  simp at hu hv
  have yu := gu.resolve_left (Ne.symm hu.1)
  have zv := gv.resolve_left (Ne.symm hv.1)
  have uz : u ≠ z := by rintro rfl; contradiction
  have vy : v ≠ y := by rintro rfl; exact no (a.sym _ _ zv)
  have ry := row4 low my mx mw mu (by simp; grind) (a.sym _ _ xy) yw yu
  have rz := row4 low mz mx mw mv (by simp; grind) (a.sym _ _ xz) zw zv
  let P := fun S : V → Prop => ¬S x ∧ ¬S w
  have h (S) (m : S ∈ L) (b : P S) :
      (S y ∨ S z) ∧ (S u ↔ ¬S y) ∧ (S v ↔ ¬S z) := by
    have t (i) (mi : i ∈ D) (s : ∀ j ∈ D, Near A i j → j ∈ [x,y,z,w]) : S y ∨ S z := by
      obtain ⟨j,l,e,p⟩ := hit a f mi m
      have := s j l e; simp at this; unfold P at b; grind
    have one (i j) (l : i ∈ D) (r : Row D A i [i,x,w,j]) (e : A i j) : S j ↔ ¬S i := by
      refine ⟨fun p q => (f.2 S m).2.1 _ _ q p e,fun q => ?_⟩
      obtain ⟨o,k,g,p⟩ := hit a f l m
      have := (r o k).mp g; simp at this; unfold P at b; grind
    exact ⟨t x mx (fun _ l => (rx _ l).mp),one _ _ my ry yu,one _ _ mz rz zv⟩
  have c := cover3 (P:=fun S => S x) (Q:=fun S => S w) (R:=P) (L:=L)
    (by intro S _; unfold P; grind)
  have i := Mass.take a f (Nat.le_of_eq cx.symm)
  have j := Mass.take a f (Nat.le_of_eq cw.symm)
  have ar := cost _ n; unfold Big at big
  by_cases e : u=v
  · subst v
    have k : num L P ≤ g (D.length-5) := by
      apply fixedList a f _ [x,y,z,w,u] (by simp; grind) (by simp [List.cons_subset,mx,my,mz,mw,mu])
      intro S m p T l q
      have s := h S m p; have t := h T l q
      unfold P at p q; simp; grind
    omega
  have cap (Q : (V → Prop) → Prop) (sub : ∀ S, Q S → P S)
      (eq : ∀ S T, Q S → Q T → (S y ↔ T y) ∧ (S z ↔ T z)) :
      num L Q ≤ g (D.length-6) := by
    apply fixedList a f _ [x,y,z,w,u,v] (by simp; grind)
      (by simp [List.cons_subset,mx,my,mz,mw,mu,mv])
    intro S m p T l q
    have s := h S m (sub S p); have t := h T l (sub T q)
    have i := eq S T p q; have sp := sub S p; have tq := sub T q
    unfold P at sp tq; simp; grind
  have p := cap (fun S => P S ∧ S y ∧ S z) (fun _ q => q.1) (by grind)
  have q := cap (fun S => P S ∧ S y ∧ ¬S z) (fun _ q => q.1) (by grind)
  have r := cap (fun S => P S ∧ ¬S y ∧ S z) (fun _ q => q.1) (by grind)
  have s := union (P:=P) (Q:=fun S => P S ∧ S y) (R:=fun S => P S ∧ ¬S y ∧ S z) L
    (by intro S m b; have := (h S m b).1; grind)
  have t := union (P:=fun S => P S ∧ S y) (Q:=fun S => P S ∧ S y ∧ S z)
    (R:=fun S => P S ∧ S y ∧ ¬S z) L (by grind)
  omega

theorem allHigh (a : Simple A) (f : IsFam A D L) (nd : D.Nodup) (n : 10 ≤ D.length)
    (big : Big D L) (low : HeavyAt D A)
    (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (d : [x,y,z,w].Nodup) (xy : A x y) (xz : A x z) (xw : A x w)
    (cx : cn D A x = 4) (cy : cn D A y = 4) (cz : cn D A z = 4) (cw : cn D A w = 4) :
    A y z := by
  apply Classical.byContradiction; intro no
  have ry := row4 low mx my mz mw d xy xz xw
  by_cases p : A y w
  · by_cases q : A z w
    · exact diamond a f nd n big low mx my mz mw d xy xz xw p q no cx cy cz cw
    have rz := row4 low mx mz my mw (by simp at d ⊢; grind) xz xy xw
    exact wedge a f n big mx mz rz cx cz cy cw
      (by simp at d; unfold Near; grind) (by
        have := fun t => q (a.sym _ _ t); simp at d; unfold Near; grind)
  have t := fun h => no (a.sym _ _ h)
  have i := fun h => p (a.sym _ _ h)
  exact wedge a f n big mx my ry cx cy cz cw (by simp at d; unfold Near; grind)
    (by simp at d; unfold Near; grind)

def Side (D : List V) (A : Graph V) (x y z w : V) :=
  [x,y,z,w].Nodup ∧ z ∈ D ∧ w ∈ D ∧ A x z ∧ A x w ∧ A z w ∧
  Row D A z [z,x,w] ∧ Row D A w [w,x,z] ∧ Row D A x [x,y,z,w]

theorem sideOrClosed (a : Simple A) (f : IsFam A D L) (nd : D.Nodup) (n : 10 ≤ D.length)
    (big : Big D L) (low : HeavyAt D A) (mx : x ∈ D) (cx : cn D A x = 4) :
    (∃ y ∈ D, ∃ z w, A x y ∧ cn D A y = 4 ∧ Side D A x y z w) ∨
    (∀ i ∈ D, Near A x i → ∀ j ∈ D, Near A i j → Near A x j) ∧
    (∀ i ∈ D, A x i → cn D A i = 4) := by
  by_cases h : ∃ i ∈ D, A x i ∧ cn D A i < 4
  · obtain ⟨z,mz,xz,cz⟩ := h
    obtain ⟨w,mw,xw,zw,cw,rz⟩ := pair a f nd n big low mx mz xz cx cz
    have xne := ne a xz; have xnw := ne a xw; have znw := ne a zw
    have rw' := row (D:=D) (A:=A) (x:=w) [w,x,z] (by simp; grind)
      (by simp [List.cons_subset,mx,mz,mw]) (by simp [Near,a.sym _ _ xw,a.sym _ _ zw]) (by simp; omega)
    obtain ⟨y,my,g,t⟩ := extra nd cx [x,z,w] rfl
    simp at t
    have xy := g.resolve_left (Ne.symm t.1)
    have d : [x,y,z,w].Nodup := by simp; grind
    have rx := row4 low mx my mz mw d xy xz xw
    have cy : cn D A y = 4 := by
      have u := low y my
      by_cases l : cn D A y < 4
      · obtain ⟨i,m,xi,yi,_⟩ := pair a f nd n big low mx my xy cx l
        have p := (rx _ m).mp (.inr xi)
        have q := ne a xi; have r := ne a yi
        have no (e : i=z) : False := by
          subst i; have := (rz _ my).mp (.inr (a.sym _ _ yi)); simp at this; grind
        have no' (e : i=w) : False := by
          subst i; have := (rw' _ my).mp (.inr (a.sym _ _ yi)); simp at this; grind
        simp at p; exact (p.elim (Ne.symm q) (fun e => e.elim (Ne.symm r) (fun b => b.elim no no'))).elim
      omega
    exact .inl ⟨y,my,z,w,xy,cy,d,mz,mw,xz,xw,zw,rz,rw',rx⟩
  right
  have hi (i) (m : i ∈ D) (e : A x i) : cn D A i = 4 := by
    have := low i m; have t : ¬cn D A i < 4 := fun p => h ⟨i,m,e,p⟩; omega
  refine ⟨?_,hi⟩
  obtain ⟨y,my,z,mz,w,mw,d,xy,xz,xw⟩ := get3 nd mx cx
  have yz := allHigh a f nd n big low mx my mz mw d xy xz xw cx (hi _ my xy) (hi _ mz xz) (hi _ mw xw)
  have yw := allHigh a f nd n big low mx my mw mz (by simp at d ⊢; grind) xy xw xz
    cx (hi _ my xy) (hi _ mw xw) (hi _ mz xz)
  have zw := allHigh a f nd n big low mx mz mw my (by simp at d ⊢; grind) xz xw xy
    cx (hi _ mz xz) (hi _ mw xw) (hi _ my xy)
  have rx := row4 low mx my mz mw d xy xz xw
  have ry := row4 low my mx mz mw (by simp at d ⊢; grind) (a.sym _ _ xy) yz yw
  have rz := row4 low mz mx my mw (by simp at d ⊢; grind) (a.sym _ _ xz) (a.sym _ _ yz) zw
  have rw' := row4 low mw mx my mz (by simp at d ⊢; grind) (a.sym _ _ xw) (a.sym _ _ yw) (a.sym _ _ zw)
  intro i m p j k q
  have := (rx _ m).mp p; simp at this
  apply (rx _ k).mpr
  rcases this with rfl|rfl|rfl|rfl
  · exact (rx _ k).mp q
  · have := (ry _ k).mp q; simp at this ⊢; grind
  · have := (rz _ k).mp q; simp at this ⊢; grind
  · have := (rw' _ k).mp q; simp at this ⊢; grind
