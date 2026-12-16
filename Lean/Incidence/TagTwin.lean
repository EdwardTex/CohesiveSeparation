import RowKeys

namespace TagTwin
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys
open Mass (num)
variable {V I K : Type} {D : List V} {P Q C : Family V} {X W E : SetOf V}
  {x : V} {d m p : Nat} {k : I → Nat} {f : I → SetOf V → K}
  {s : SetOf V → SetOf V}

structure Flip (s : SetOf V → SetOf V) : Prop where
  inv : ∀ X, s (s X)=X
  mono : ∀ {X Y}, sub X Y → sub (s X) (s Y)

theorem Flip.reflect (a : Flip s) {Y : SetOf V} (h : sub (s X) (s Y)) : sub X Y := by
  have t := a.mono h
  rwa [a.inv,a.inv] at t

theorem larger (g : Ground D) (a : Flip s) (X : SetOf V) : num D X ≤ num D (s X) := by
  by_cases e : num D X=0
  · omega
  obtain ⟨Y,_,u,t⟩ := fill g (A:=FaceBlocks.nil V) (B:=X) (r:=num D X-1)
    (fun _ i => i.elim) (by rw [FaceBlocks.zero]; omega) (by omega)
  have strict : ¬sub (s X) (s Y) := by
    intro h
    have := Mass.mono D (fun z _ => a.reflect h z)
    omega
  obtain ⟨y,z⟩ := Classical.not_forall.mp strict
  obtain ⟨v,n⟩ := Classical.not_imp.mp z
  have := Mass.strict (g.all y) v n (fun z _ => a.mono u z)
  have l := larger g a Y
  omega
termination_by num D X
decreasing_by omega

theorem Flip.size (a : Flip s) (g : Ground D) (X : SetOf V) : num D (s X)=num D X := by
  have u := larger g a (s X)
  rw [a.inv] at u
  exact Nat.le_antisymm u (larger g a X)

/-- The replacement may depend on the demand. All other channels need
    only reflect key equality. No survival oracle appears in this test. -/
structure Substitute (D : List V) (P : Family V) (m : Nat) (f : I → SetOf V → K)
    (x : V) (i : I) (s : SetOf V → SetOf V) : Prop extends Flip s where
  row : ∀ W, P W → num D W=m → P (s W)
  reflectKey : ∀ j T W, P T → num D T=m → P W → num D W=m →
    f j (s T)=f j (s W) → f j T=f j W
  replace : ∀ W, P W → num D W=m → W x →
    ¬s W x ∧ (∀ z, W z → z ≠ x → s W z) ∧ f i (s W)=f i W

def covered (D : List V) (P : Family V) (m : Nat) (f : I → SetOf V → K) (x : V) :=
  ∀ i, ∃ s, Substitute D P m f x i s

theorem transfer (g : Ground D) (e : FaceGlobal.agrees D p P Q)
    (l : p ≤ m) (c : covered D P m f x) : covered D Q m f x := by
  intro i
  obtain ⟨s,a⟩ := c i
  have b (Y) (y : Q Y) (n : num D Y=m) := (e Y (by omega)).mpr y
  refine ⟨s,a.toFlip,?_,fun j T W v t w n =>
    a.reflectKey j T W (b T v t) t (b W w n) n,fun W v n => a.replace W (b W v n) n⟩
  intro W v n
  exact (e _ (by rw [a.size g,n]; exact l)).mp (a.row W (b W v n) n)

theorem activeFlip (g : Ground D) (h : hereditary P) {i : I}
    (a : Substitute D P m f x i s) (t : active D P d m k f W) :
    active D P d m k f (s W) := by
  let C := fun T => active D P d m k f (s T)
  refine greatest h (C:=C) ?_ _ (by unfold C; rwa [a.inv])
  constructor
  · intro T v
    have y := a.row _ v.1 v.2.1
    rw [a.inv] at y
    exact ⟨y,(a.size g T).symm.trans v.2.1⟩
  rintro X n ⟨T,y,v⟩ j
  have r := y.2.2 (s X) ((a.size g X).trans n) (a.mono v)
  let R := fun z c => ∃ Y, P Y ∧ num D Y=m ∧ f j Y=z ∧ f j (s Y)=c
  apply mapMany R _ _ (extensions r j)
  · rintro z ⟨Y,b,l,e⟩
    have u := a.mono l
    rw [a.inv] at u
    exact ⟨_,⟨s Y,by unfold C; rwa [a.inv],u,rfl⟩,Y,b.1,b.2.1,e,rfl⟩
  rintro _ _ _ ⟨Y,b,n,rfl,r⟩ ⟨Z,c,l,rfl,v⟩
  exact a.reflectKey j Y Z b n c l (r.trans v.symm)

/-- Missing a covered point is enough to freeze an old object, even
    when other old objects are promoted in the same insertion. -/
theorem frozen (g : Ground D) (h : hereditary P) (c : covered D P m f x)
    (u : E x) (v : ¬X x) (t : survives D P d m k f X) :
    survives D (old P E) d m k f X := by
  let S := fun Y => survives D P d m k f Y ∧ ¬Y x
  refine ⟨S,?_,t,v⟩
  rintro Y ⟨y,b⟩
  have obj := (Keyed.greatest _ y).1
  refine ⟨⟨⟨obj.1,fun z => b (z x u)⟩,obj.2⟩,fun i _ => BlockTools.mono ?_ (extensions y i)⟩
  rintro z ⟨T,a,l,e⟩
  have alt : ∃ Z, active D P d m k f Z ∧ sub Y Z ∧ f i Z=z ∧ ¬Z x := by
    by_cases n : T x
    · obtain ⟨s,q⟩ := c i
      obtain ⟨no,ok,r⟩ := q.replace T a.1 a.2.1 n
      exact ⟨_,activeFlip g h q a,fun w j => ok w (l w j) (fun m => b (m ▸ j)),r.trans e,no⟩
    exact ⟨_,a,l,e,n⟩
  obtain ⟨Z,q,r,m,n⟩ := alt
  exact ⟨Z,⟨⟨q.1,fun v => n (v x u)⟩,q.2.1,r,m⟩,
    fun H w => ⟨q.2.2 H w.1 w.2,fun e => n (w.2 _ e)⟩⟩

theorem localize (g : Ground D) (h : hereditary P) (v : survives D P d m k f X)
    (n : ¬survives D (old P E) d m k f X) :
    sub (fun x => E x ∧ covered D P m f x) X :=
  fun _ c => Classical.byContradiction fun y => n (frozen g h c.2 c.1 y v)

theorem all (g : Ground D) (h : hereditary P) (c : sub E (covered D P m f)) :
    ¬gain D P E d m k f := by
  rintro ⟨X,t,_,v,n⟩
  exact t.2 (fun x y => localize g h v n x ⟨y,c _ y⟩)
end TagTwin
