import ColorGraph
import HubTruss

namespace FaceBranch
open DeltaFamily Incidence Cone FaceCount FaceBarrier Mass BlockTools
variable {V : Type} {D : List V} {P : Family V} {X W E F H : SetOf V} {r s k m : Nat}

def top (P : Family V) (D : List V) (s : Nat) :=
  ∀ W, P W → num D W = s → maximal P W

def gain (P : Family V) (D : List V) (E : SetOf V) (r s k : Nat) :=
  ∃ X, (faces (old P E) D r s).obj X ∧ live (faces P D r s) k X ∧
    ¬live (faces (old P E) D r s) k X

theorem first (her : hereditary P) (g : gain P D E r s k) :
    ∃ W, sub E W ∧ active P D r s k W := by
  obtain ⟨X,W,_,_,n,w⟩ := (boundary (extension her)).mp g
  exact ⟨W,Classical.byContradiction (fun a => n ⟨⟨w.1.1,a⟩,w.1.2⟩),
    w.1.1,w.1.2,fun _ i j => w.2.2 _ ⟨i,j⟩⟩

theorem same (d : Ground D) (a : sub X W) (n : num D X = num D W) : X = W := by
  refine antisym a (fun x p => Classical.byContradiction fun f => ?_)
  have u := Mass.strict (d.all x) p f (fun _ _ => a _)
  omega

theorem extensions (l : live (faces P D r s) k X) :
    Many k (fun W => sub X W ∧ active P D r s k W) :=
  BlockTools.mono (fun _ w => ⟨w.2.1.2,w.1.1,w.1.2,fun _ i j => w.2.2 _ ⟨i,j⟩⟩)
    (greatest X l).2

/-- Each branch fixes an extra vertex. Different choices may not
    occur together in a face even if the parent coordinates are forgotten. -/
def split (P : Family V) (D : List V) (r s k m : Nat) :=
  ∀ X, live (faces P D r s) k X →
  ∃ z : Fin m → V,
    (∀ i, ¬X (z i) ∧ ∃ W, sub X W ∧ active P D r s k W ∧ W (z i)) ∧
    ∀ i j F, P F → num D F = s → F (z i) → F (z j) → i = j

theorem multiply {A : Type} {n : Nat} {Q : Fin m → A → Prop} (pos : 0 < n)
    (many : ∀ i, Many n (Q i)) (dis : ∀ i j x, Q i x → Q j x → i = j) :
    Many (m*n) (fun x => ∃ i, Q i x) := by
  let f := fun i => Classical.choose (many i)
  have h (i) : (∀ j, Q i (f i j)) ∧ ∀ j l, f i j = f i l → j = l :=
    Classical.choose_spec (many i)
  let u (a : Fin (m*n)) : Fin m := ⟨a.val / n,(Nat.div_lt_iff_lt_mul pos).mpr a.isLt⟩
  let v (a : Fin (m*n)) : Fin n := ⟨a.val % n,Nat.mod_lt _ pos⟩
  refine ⟨fun a => f (u a) (v a),fun a => ⟨_,(h _).1 _⟩,?_⟩
  intro a b e
  change f (u a) (v a) = f (u b) (v b) at e
  have t : u a = u b := dis _ _ _ ((h (u a)).1 (v a)) (e.symm ▸ (h (u b)).1 (v b))
  have g : v a = v b := (h (u b)).2 _ _ (by rwa [t] at e)
  have l : a.val / n = b.val / n := congrArg Fin.val t
  have j : a.val % n = b.val % n := congrArg Fin.val g
  exact Fin.ext (by rw [←Nat.mod_add_div a.val n,j,l,Nat.mod_add_div])

/-- The branch count uses every free object coordinate. The last
    factor counts the distinct witnesses of the completed object. -/
theorem grow {W E : SetOf V} (d : Ground D) (rs : r ≤ s) (pos : 0 < k) (mp : 0 < m)
    (branch : split P D r s k m) (a : active P D r s k W) (e : sub E W)
    (le : num D E ≤ r) :
    Many (m^(r-num D E)*k) (fun T => sub E T ∧ active P D r s k T) := by
  by_cases t : num D E = r
  · rw [t,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    exact extensions (a.2.2 E t e)
  obtain ⟨X,j,i,n⟩ := fill d e le (a.2.1.symm ▸ rs)
  obtain ⟨z,p,q⟩ := branch X (a.2.2 _ n i)
  let T := fun l => put E (z l)
  have size (l) : num D (T l) = num D E + 1 :=
    plus d E (fun b => (p l).1 (j _ b))
  let Q := fun l Y => sub (T l) Y ∧ active P D r s k Y
  have u (l) : Many (m^(r-(num D E+1))*k) (Q l) := by
    obtain ⟨Y,x,g,h⟩ := (p l).2
    have v : sub (T l) Y := fun _ s => s.elim (comp j x _) (fun w => w.symm ▸ h)
    have b := grow d rs pos mp branch g v (by rw [size]; omega)
    rw [size] at b
    exact b
  have b := multiply (Q:=Q) (Nat.mul_pos (Nat.pow_pos mp) pos) u
    (fun l v Y f g => q l v Y f.2.1 f.2.2.1 (f.1 _ (.inr rfl)) (g.1 _ (.inr rfl)))
  rw [show r - num D E = r - (num D E + 1) + 1 by omega,Nat.pow_succ',
    Nat.mul_assoc]
  apply BlockTools.mono _ b
  rintro Y ⟨l,h,g⟩
  exact ⟨fun x f => h x (.inl f),g⟩
termination_by r - num D E
decreasing_by
  have sz : num D (put E (z l)) = num D E + 1 := size l
  omega

theorem births (her : hereditary P) (d : Ground D) (rs : r ≤ s) (pos : 0 < k)
    (mp : 0 < m) (cap : top P D s) (branch : split P D r s k m)
    (le : num D E ≤ r) (g : gain P D E r s k) :
    Many (m^(r-num D E)*k) (birth P E) := by
  obtain ⟨W,e,a⟩ := first her g
  exact BlockTools.mono (fun Y p => birthIff.mpr ⟨cap Y p.2.1 p.2.2.1,p.1⟩)
    (grow d rs pos mp branch a e le)

theorem binary (cl : ColorLayer.pairwise P) (cap : top P D s) (k2 : 2 ≤ k) :
    split P D r s k 2 := by
  intro X l
  obtain ⟨A,B,⟨a,g⟩,⟨b,h⟩,ne⟩ := HubTruss.pair (weaken k2 (extensions l))
  have bad : ¬P (union A B) := by
    intro u
    have p := (cap A g.1 g.2.1).2 _ u (fun _ f => .inl f)
    have q := (cap B h.1 h.2.1).2 _ u (fun _ f => .inr f)
    exact ne (antisym (fun _ f => q _ (.inl f)) (fun _ f => p _ (.inr f)))
  have fail : ∃ x y, A x ∧ B y ∧ ¬∃ T, P T ∧ T x ∧ T y := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply cl
    rintro x y (u|u) (v|v)
    · exact ⟨_,g.1,u,v⟩
    · exact Classical.byContradiction fun j => no ⟨x,y,u,v,j⟩
    · obtain ⟨T,p,f,e⟩ := Classical.byContradiction (fun j => no ⟨y,x,v,u,j⟩)
      exact ⟨_,p,e,f⟩
    exact ⟨_,h.1,u,v⟩
  obtain ⟨x,y,u,v,m⟩ := fail
  refine ⟨fun i => if i = 0 then x else y,?_,?_⟩
  · intro i; dsimp only; split
    · exact ⟨fun e => m ⟨_,h.1,b _ e,v⟩,_,a,g,u⟩
    exact ⟨fun e => m ⟨_,g.1,u,a _ e⟩,_,b,h,v⟩
  intro i j T p _
  dsimp only
  split <;> split <;> intro f e
  · omega
  · exact (m ⟨_,p,f,e⟩).elim
  · exact (m ⟨_,p,e,f⟩).elim
  omega

theorem extra (d : Ground D) (l : live (faces P D r (r+1)) k X) :
    Many k (fun z => ¬X z ∧ active P D r (r+1) k (put X z)) := by
  obtain ⟨f,h,i⟩ := extensions l
  have n : num D X = r := (greatest X l).1.2
  have e (j) : ∃ z, ¬X z ∧ f j = put X z := by
    have u := (h j).2.2.1
    obtain ⟨z,g,p⟩ := gap (show num D X < num D (f j) by omega)
    refine ⟨z,p,(same d (X:=put X z) (W:=f j)
      (fun _ m => m.elim ((h j).1 _) (fun q => q.symm ▸ g)) ?_).symm⟩
    rw [plus d _ p,n,u]
  let z := fun j => Classical.choose (e j)
  have a (j) : ¬X (z j) ∧ f j = put X (z j) := Classical.choose_spec (e j)
  refine ⟨z,fun j => ⟨(a j).1,?_⟩,fun u v t => i u v ?_⟩
  · rw [←(a j).2]; exact (h j).2
  rw [(a u).2,(a v).2,t]

theorem adjacent (d : Ground D) (cl : ColorLayer.pairwise P) (cap : top P D (r+1)) :
    split P D r (r+1) k k := by
  intro X l
  obtain ⟨f,h,i⟩ := extra d l
  refine ⟨f,fun j => ⟨(h j).1,_,fun _ p => .inl p,(h j).2,.inr rfl⟩,?_⟩
  intro u v T p _ a b
  let Y := put (put X (f u)) (f v)
  have g : P Y := by
    apply cl
    rintro x y ((s|rfl)|rfl) ((t|rfl)|rfl)
    · exact ⟨_,(h u).2.1,.inl s,.inl t⟩
    · exact ⟨_,(h u).2.1,.inl s,.inr rfl⟩
    · exact ⟨_,(h v).2.1,.inl s,.inr rfl⟩
    · exact ⟨_,(h u).2.1,.inr rfl,.inl t⟩
    · exact ⟨_,p,a,a⟩
    · exact ⟨_,p,a,b⟩
    · exact ⟨_,(h v).2.1,.inr rfl,.inl t⟩
    · exact ⟨_,p,b,a⟩
    exact ⟨_,p,b,b⟩
  have j := (cap _ (h u).2.1 (h u).2.2.1).2 Y g (fun _ t => .inl t)
  exact i u v ((j _ (.inr rfl)).resolve_left (h v).1).symm

/-- Minimize the number of covered vertices in a surviving object. -/
theorem least {X : SetOf V} (D : List V) (H : SetOf V)
    (l : live (faces P D r s) k X) :
    ∃ Y, live (faces P D r s) k Y ∧ ∀ Z, live (faces P D r s) k Z →
      num D (fun x => Y x ∧ H x) ≤ num D (fun x => Z x ∧ H x) := by
  by_cases b : ∀ Z, live (faces P D r s) k Z →
      num D (fun x => X x ∧ H x) ≤ num D (fun x => Z x ∧ H x)
  · exact ⟨X,l,b⟩
  obtain ⟨Y,u⟩ := Classical.not_forall.mp b
  obtain ⟨g,t⟩ := Classical.not_imp.mp u
  have := Nat.lt_of_not_ge t
  exact least D H g
termination_by num D (fun x => X x ∧ H x)

theorem width (d : Ground D)
    (cover : ∀ W, P W → num D W = r+1 → ∃ z, W z ∧ H z)
    (l : live (faces P D r (r+1)) k X) : Many k H := by
  obtain ⟨Y,f,minimal⟩ := least D H l
  apply BlockTools.mono _ (extra d f)
  rintro z ⟨n,u,v,t⟩
  obtain ⟨x,b,g⟩ := cover _ u v
  rcases b with a|rfl
  · apply Classical.byContradiction
    intro neg
    let Z := drop (put Y z) x
    have m : num D Z + 1 = num D (put Y z) :=
      FrozenBound.minus d.nd _ _ (d.all x) (.inl a)
    have w := minimal Z (t Z (by omega) (fun _ e => e.1))
    have j : ¬(Z x ∧ H x) := fun r => r.1.2 rfl
    have o := Mass.strict (P:=fun y => Z y ∧ H y) (Q:=fun y => Y y ∧ H y) (d.all x) ⟨a,g⟩ j
      (fun y _ e => ⟨e.1.1.resolve_right (fun b => neg (b ▸ e.2)),e.2⟩)
    omega
  exact g

/-- A cover by at most n points exists if we cannot choose n+1. -/
theorem shortlist {n : Nat} {A : SetOf V} (h : ¬Many (n+1) A) :
    ∃ L : List V, L.length ≤ n ∧ ∀ x, A x → x ∈ L := by
  by_cases b : ∃ x, A x
  · obtain ⟨x,u⟩ := b
    cases n with
    | zero => exact (h ⟨fun _ => x,fun _ => u,fun _ _ _ => by omega⟩).elim
    | succ n =>
      have j : ¬Many (n+1) (drop A x) := fun p => h
        (BlockTools.mono (fun _ g => g.elim (fun e => e.symm ▸ u) And.left)
          (addOne x p (fun g => g.2 rfl)))
      obtain ⟨L,a,t⟩ := shortlist j
      refine ⟨x::L,Nat.succ_le_succ a,fun y v => List.mem_cons.mpr ?_⟩
      by_cases e : y = x
      · exact .inl e
      exact .inr (t _ ⟨v,e⟩)
  exact ⟨[],Nat.zero_le _,fun y v => (b ⟨y,v⟩).elim⟩
termination_by n

def tuples (X : SetOf V) : List (SetOf V) → SetOf V → Prop
  | [], W => W = X
  | A::L, W => ∃ z Y, A z ∧ tuples X L Y ∧ W = put Y z

theorem box {n : Nat} (X : SetOf V) (L : List (SetOf V))
    (small : ∀ A ∈ L, ¬Many (n+1) A) :
    ∃ T : List (SetOf V), T.length ≤ n^L.length ∧ ∀ W, tuples X L W → W ∈ T := by
  induction L with
  | nil => exact ⟨[X],by simp,fun W u => by simpa [tuples] using u⟩
  | cons A L ih =>
    obtain ⟨R,h,t⟩ := shortlist (small A (by simp))
    obtain ⟨T,a,b⟩ := ih (fun B u => small B (List.mem_cons_of_mem _ u))
    let f := fun x => T.map (fun Y => put Y x)
    have len (U : List V) : (U.flatMap f).length = U.length*T.length := by
      induction U with
      | nil => simp
      | cons x U ih => simp [f] at ih ⊢; rw [ih,Nat.succ_mul,Nat.add_comm]
    refine ⟨R.flatMap f,?_,?_⟩
    · rw [len,List.length_cons,Nat.pow_succ']
      exact Nat.mul_le_mul h a
    intro W u
    obtain ⟨z,Y,v,g,rfl⟩ := u
    exact List.mem_flatMap.mpr ⟨z,t _ v,List.mem_map.mpr ⟨Y,b _ g,rfl⟩⟩

/-- The remaining parts of a transversal list all possible completions.
    Each entry in a part is used by at least one active extension. -/
def coordinates (P : Family V) (D : List V) (r s k : Nat) :=
  ∀ X, live (faces P D r s) k X →
  ∃ L : List (SetOf V), L.length = s-r ∧
    (∀ W, sub X W → active P D r s k W → tuples X L W) ∧
    ∀ A ∈ L, (∀ z, A z → ¬X z ∧ ∃ W, sub X W ∧ active P D r s k W ∧ W z) ∧
      ∀ u v, A u → A v → ∀ T, P T → num D T = s → T u → T v → u = v

theorem partite {n : Nat} (parts : coordinates P D r s k) (root : n^(s-r) < k) :
    split P D r s k (n+1) := by
  intro X l
  obtain ⟨L,e,t,h⟩ := parts X l
  by_cases big : ∃ A ∈ L, Many (n+1) A
  · obtain ⟨A,j,f,a,b⟩ := big
    exact ⟨f,fun i => (h A j).1 _ (a i),
      fun i v T p m u g => b i v ((h A j).2 _ _ (a i) (a v) T p m u g)⟩
  obtain ⟨T,u,v⟩ := box (n:=n) X L (fun A j a => big ⟨A,j,a⟩)
  rw [e] at u
  exact (Nat.not_le.mpr root (Nat.le_trans
    (bound (extensions l) (fun W a => v W (t W a.1 a.2))) u)).elim

theorem transversal {n : Nat} (her : hereditary P) (d : Ground D) (rs : r ≤ s)
    (cap : top P D s) (parts : coordinates P D r s k) (root : n^(s-r) < k)
    (le : num D E ≤ r) (g : gain P D E r s k) :
    Many ((n+1)^(r-num D E)*k) (birth P E) :=
  births her d rs (Nat.lt_of_le_of_lt (Nat.zero_le _) root) (Nat.succ_pos n) cap
    (partite parts root) le g


/-- Only objects containing the inserted tuple must get all their
    support locally. An old object can also have external witnesses. -/
def relative (D : List V) (E : SetOf V) (r k : Nat) (C : Family V) :=
  ∀ W, C W → ∀ X, sub E X → sub X W → num D X = r →
    Many k (fun Y => C Y ∧ sub X Y)

theorem extract (her : hereditary P) (g : gain P D E r s k) :
    ∃ C : Family V, (∃ W, C W) ∧ (∀ W, C W → sub E W ∧ P W ∧ num D W = s) ∧
      relative D E r k C := by
  obtain ⟨W,e,a⟩ := first her g
  refine ⟨fun Y => sub E Y ∧ active P D r s k Y,⟨W,e,a⟩,
    fun _ t => ⟨t.1,t.2.1,t.2.2.1⟩,?_⟩
  intro T b X j i n
  exact BlockTools.mono (fun _ h => ⟨⟨comp j h.1,h.2⟩,h.1⟩)
    (extensions (b.2.2.2 _ n i))

/-- If the star of a vertex cannot stand alone, a one-point exchange
    gives an old object with positive but insufficient local support. -/
theorem port {C : Family V} {v x : V} (d : Ground D) (e : E x)
    (all : ∀ W, C W → sub E W) (ready : relative D E r k C)
    (fails : ¬relative D E r k (fun W => C W ∧ W v)) :
    ∃ T, num D T = r ∧ ¬sub E T ∧ sub (drop E x) T ∧ (∃ W, C W ∧ sub T W) ∧
      ¬Many k (fun W => C W ∧ sub T W) := by
  apply Classical.byContradiction
  intro no
  apply fails
  rintro W ⟨a,b⟩ X u h n
  by_cases t : X v
  · exact BlockTools.mono (fun _ q => ⟨⟨q.1,q.2 _ t⟩,q.2⟩) (ready W a X u h n)
  let T := drop (put X v) x
  have l : num D T + 1 = num D (put X v) :=
    FrozenBound.minus d.nd _ _ (d.all x) (.inl (u _ e))
  rw [plus d _ t,n] at l
  have w : sub T W := fun _ p => p.1.elim (h _) (fun g => g.symm ▸ b)
  have j : ¬sub E T := fun f => (f x e).2 rfl
  have m : Many k (fun Y => C Y ∧ sub T Y) :=
    Classical.byContradiction fun q => no ⟨T,by omega,j,fun _ h => ⟨.inl (u _ h.1),h.2⟩,⟨W,a,w⟩,q⟩
  apply BlockTools.mono _ m
  rintro Y ⟨g,i⟩
  refine ⟨⟨g,i v ⟨.inr rfl,fun a => t (a.symm ▸ u x e)⟩⟩,?_⟩
  intro y z
  by_cases eq : y = x
  · exact eq.symm ▸ all Y g x e
  exact i y ⟨.inl z,eq⟩

end FaceBranch
