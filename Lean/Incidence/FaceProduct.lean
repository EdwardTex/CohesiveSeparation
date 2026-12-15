import FaceShadow

namespace FaceProduct
open DeltaFamily FaceCount FaceBranch FaceShadow Mass Cone
variable {V : Type} {D : List V} {P C : Family V} {A E X Y W Z : SetOf V}
  {p r s k b n a : Nat}

/-- Partition n into parts of size b and at most one smaller part.
    A part of size a costs a+1. -/
def rate (b n : Nat) := (b+1)^(n/b)*(n%b+1)

theorem base (h : n < b) : rate b n = n+1 := by
  simp [rate,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem shift (pos : 0 < b) (n u : Nat) :
    rate b (n+b*u) = (b+1)^u * rate b n := by
  simp only [rate,Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left]
  rw [Nat.add_comm (n/b),Nat.pow_add,Nat.mul_assoc]

theorem small (pos : 0 < b) (h : n < b) (le : a ≤ b) :
    rate b (n+a) ≤ (a+1)*(n+1) := by
  by_cases w : n+a < b
  · rw [base w,Nat.succ_mul,Nat.mul_succ]
    omega
  let t := n+a-b
  have m : t < b := by dsimp [t]; omega
  rw [show n+a = t+b*1 by dsimp [t]; omega,shift pos,base m,Nat.pow_one]
  have i : (b+1)*(t+1) + (b-a)*(b-n) = (a+1)*(n+1) := by
    have f : (b-a)+t=n := by dsimp [t]; omega
    have g : (b-n)+t=a := by dsimp [t]; omega
    have j : b = (b-a)+(b-n)+t := by omega
    generalize b-a = x at *
    generalize b-n = y at *
    rw [j,←f,←g]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    rw [Nat.mul_comm y x,Nat.mul_comm t x]
    omega
  omega

theorem cost (pos : 0 < b) (le : a ≤ b) :
    rate b n ≤ (a+1)*rate b (n-a) := by
  by_cases q : n < a
  · rw [base (show n < b by omega),Nat.sub_eq_zero_of_le (by omega : n ≤ a),base pos,
      Nat.mul_one]
    omega
  let u := n-a
  have w := Nat.mod_lt u pos
  have i := Nat.mod_add_div u b
  have m : n = (u%b+a)+b*(u/b) := by omega
  change rate b n ≤ (a+1)*rate b u
  conv => lhs; rw [m,shift pos]
  conv => rhs; arg 2; rw [←i,shift pos,base w]
  rw [Nat.mul_left_comm (a+1)]
  exact Nat.mul_le_mul_left _ (small pos w le)

theorem enumerate (d : Ground D) (Z : SetOf V) : Many (num D Z) Z := by
  let L := MoonBound.inside D Z
  have nd : L.Nodup := List.Pairwise.sublist List.filter_sublist d.nd
  have lt {i j : Fin L.length} (e : L.get i = L.get j) : ¬i.val < j.val :=
    fun q => List.pairwise_iff_getElem.mp nd i.val j.val i.isLt j.isLt q e
  refine ⟨L.get,fun i => (Mass.mem.mp (L.get_mem i)).2,?_⟩
  intro i j e
  have := lt e
  have := lt e.symm
  exact Fin.ext (by omega)

/-- A partial face X has an extension in the specified witness family. -/
def occurs (C : Family V) (X : SetOf V) := ∃ W, C W ∧ sub X W

theorem shrink {Y : SetOf V} (d : Ground D) (bad : ¬occurs C (union X Y)) :
    ∃ Z, sub Z Y ∧ ¬occurs C (union X Z) ∧
      ∀ x, Z x → occurs C (union X (drop Z x)) := by
  by_cases t : ∀ x, Y x → occurs C (union X (drop Y x))
  · exact ⟨Y,reflSub _,bad,t⟩
  obtain ⟨x,f⟩ := Classical.not_forall.mp t
  obtain ⟨u,g⟩ := Classical.not_imp.mp f
  obtain ⟨Z,j,b,c⟩ := shrink d g
  exact ⟨Z,fun _ e => (j _ e).1,b,c⟩
termination_by num D Y
decreasing_by
  have i : num D (drop Y x) + 1 = num D Y := FrozenBound.minus d.nd _ _ (d.all _) u
  omega

/-- The local obstruction width can exceed the physical record size. -/
def bounded (D : List V) (p : Nat) (P : Family V) :=
  ∀ X, ¬P X → ∃ Y, num D Y ≤ p ∧ sub Y X ∧ ¬P Y

theorem boundedOfUniform (h : uniform D p P) : bounded D p P := by
  intro X n
  obtain ⟨Y,z⟩ := Classical.not_forall.mp (mt (h X).mpr n)
  obtain ⟨l,z⟩ := Classical.not_imp.mp z
  obtain ⟨w,z⟩ := Classical.not_imp.mp z
  exact ⟨Y,Nat.le_of_eq l,w,z⟩

theorem smallObstruction (d : Ground D) (herP : hereditary P) (h : bounded D p P) (cap : top P D s)
    (good : ∀ W, C W → P W ∧ num D W = s)
    (two : Many 2 (fun W => C W ∧ sub X W)) :
    ∃ Z, 2 ≤ num D Z ∧ num D Z ≤ p ∧ ¬occurs C (union X Z) ∧
      ∀ x, Z x → occurs C (union X (drop Z x)) ∧
        num D (union X (drop Z x)) = num D X + (num D Z - 1) := by
  obtain ⟨A,B,⟨u,i⟩,⟨v,j⟩,ne⟩ := HubTruss.pair two
  have b : ¬P (union A B) := by
    intro g
    have a := (cap A (good _ u).1 (good _ u).2).2 _ g (fun _ t => .inl t)
    have c := (cap B (good _ v).1 (good _ v).2).2 _ g (fun _ t => .inr t)
    exact ne (antisym (fun _ t => c _ (.inl t)) (fun _ t => a _ (.inr t)))
  obtain ⟨Y,l,w,z⟩ := h _ b
  have bad : ¬occurs C (union X Y) := by
    rintro ⟨T,g,m⟩
    exact z (herP Y T (fun _ y => m _ (.inr y)) (good _ g).1)
  obtain ⟨Z,y,f,g⟩ := shrink d bad
  have miss (T) (t : C T) (e : sub X T) : ∃ x, Z x ∧ ¬T x := by
    apply Classical.byContradiction
    intro no
    exact f ⟨T,t,fun x q => q.elim (e x) (fun a =>
      Classical.byContradiction fun n => no ⟨x,a,n⟩)⟩
  have sep : ∀ x, Z x → ¬X x := by
    intro x a q
    obtain ⟨T,t,e⟩ := g x a
    apply f
    refine ⟨T,t,fun z p => p.elim (fun c => e _ (.inl c)) ?_⟩
    intro c
    by_cases eq : z = x
    · exact eq.symm ▸ e x (.inl q)
    exact e _ (.inr ⟨c,eq⟩)
  obtain ⟨x,a,m⟩ := miss A u i
  obtain ⟨z,t,n⟩ := miss B v j
  have diff : z ≠ x := fun e => n (e.symm ▸ (w _ (y _ a)).resolve_left m)
  have ct (q) (e : Z q) : num D (drop Z q)+1 = num D Z :=
    FrozenBound.minus d.nd _ _ (d.all _) e
  have lower := Mass.one (d.all z) (show drop Z x z from ⟨t,diff⟩)
  refine ⟨Z,by have := ct x a; omega,Nat.le_trans (Mass.mono D (fun _ _ => y _)) l,f,?_⟩
  intro q e
  have eq : rest (union X (drop Z q)) X = drop Z q :=
    antisym (fun _ t => t.1.resolve_left t.2)
      (fun _ t => ⟨.inr t,sep _ t.1⟩)
  refine ⟨g q e,?_⟩
  rw [splitSize D (A:=X) (B:=union X (drop Z q)) (fun _ t => .inl t),eq]
  have := ct q e
  omega

theorem obstruction (d : Ground D) (h : uniform D p P) (cap : top P D s)
    (good : ∀ W, C W → P W ∧ num D W = s)
    (two : Many 2 (fun W => C W ∧ sub X W)) :
    ∃ Z, 2 ≤ num D Z ∧ num D Z ≤ p ∧ ¬occurs C (union X Z) ∧
      ∀ x, Z x → occurs C (union X (drop Z x)) ∧
        num D (union X (drop Z x)) = num D X + (num D Z - 1) :=
  smallObstruction d (her h) (boundedOfUniform h) cap good two

theorem positive (b n : Nat) : 0 < rate b n :=
  Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)

theorem growBounded {X : SetOf V} (d : Ground D) (herP : hereditary P) (h : bounded D p P) (cap : top P D s)
    (p2 : 2 ≤ p) (rs : r ≤ s) (k2 : 2 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E X) (occ : occurs C X) :
    Many (rate (p-1) (r+1-num D X)) (fun W => C W ∧ sub X W) := by
  have pos : 0 < p-1 := by omega
  by_cases done : r < num D X
  · obtain ⟨W,c,i⟩ := occ
    rw [Nat.sub_eq_zero_of_le done,base pos]
    exact ⟨fun _ => W,fun _ => ⟨c,i⟩,fun _ _ _ => by omega⟩
  have many : Many 2 (fun W => C W ∧ sub X W) := by
    obtain ⟨W,c,i⟩ := occ
    obtain ⟨T,l,m,n⟩ := fill d i (Nat.le_of_not_gt done)
      (Nat.le_trans rs (Nat.le_of_eq (good _ c).2.symm))
    exact BlockTools.mono (fun _ g => ⟨g.1,comp l g.2⟩)
      (BlockTools.weaken k2 (rel _ c _ (comp e l) m n))
  obtain ⟨Z,l,m,b,t⟩ := smallObstruction d herP h cap good many
  obtain ⟨f,u,v⟩ := enumerate d Z
  let A := fun i => union X (drop Z (f i))
  let Q := fun i W => C W ∧ sub (A i) W
  let a := num D Z - 1
  let n := r+1-num D X
  have size (i) : num D (A i) = num D X + a := (t _ (u i)).2
  have next (i) : Many (rate (p-1) (n-a)) (Q i) := by
    have g := growBounded d herP h cap p2 rs k2 good rel
      (X:=A i) (fun _ q => .inl (e _ q)) (t _ (u i)).1
    rw [size,←Nat.sub_sub] at g
    exact g
  have dis (i j W) (c : Q i W) (g : Q j W) : i = j := by
    apply v
    apply Classical.byContradiction
    intro ne
    apply b
    refine ⟨W,c.1,?_⟩
    rintro x (q|q)
    · exact c.2 _ (.inl q)
    by_cases w : x = f i
    · exact g.2 _ (.inr ⟨q,fun z => ne (w.symm.trans z)⟩)
    exact c.2 _ (.inr ⟨q,w⟩)
  have le : rate (p-1) n ≤ num D Z * rate (p-1) (n-a) := by
    have z := cost (n:=n) pos (a:=a) (by dsimp [a]; omega)
    rwa [show a+1 = num D Z by dsimp [a]; omega] at z
  apply BlockTools.mono _ (BlockTools.weaken le
    (FaceBranch.multiply (Q:=Q) (positive _ _) next dis))
  rintro W ⟨_,c,i⟩
  exact ⟨c,fun _ q => i _ (.inl q)⟩
termination_by r+1-num D X
decreasing_by
  have a1 : 1 ≤ a := by dsimp [a]; omega
  rw [size]
  omega

theorem grow {X : SetOf V} (d : Ground D) (h : uniform D p P) (cap : top P D s)
    (p2 : 2 ≤ p) (rs : r ≤ s) (k2 : 2 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E X) (occ : occurs C X) :
    Many (rate (p-1) (r+1-num D X)) (fun W => C W ∧ sub X W) :=
  growBounded d (her h) (boundedOfUniform h) cap p2 rs k2 good rel e occ

theorem localBound (d : Ground D) (h : uniform D p P) (cap : top P D s)
    (p2 : 2 ≤ p) (rs : r ≤ s) (k2 : 2 ≤ k) (edit : num D E = p)
    (f : feasible D E r s k P) :
    Many (rate (p-1) (r+1-p)) (birth P E) := by
  obtain ⟨C,⟨W,c⟩,g,t⟩ := f
  have j := grow d h cap p2 rs k2 (C:=C) (fun _ u => (g _ u).2) t
    (reflSub E) ⟨W,c,(g W c).1⟩
  rw [edit] at j
  exact BlockTools.mono (fun _ u => birthIff.mpr
    ⟨cap _ (g _ u.1).2.1 (g _ u.1).2.2,u.2⟩) j

theorem promotion (d : Ground D) (h : uniform D p P) (cap : top P D s)
    (p2 : 2 ≤ p) (rs : r ≤ s) (k2 : 2 ≤ k) (edit : num D E = p)
    (g : gain P D E r s k) :
    Many (rate (p-1) (r+1-p)) (birth P E) :=
  localBound d h cap p2 rs k2 edit (extract (her h) g)

end FaceProduct
