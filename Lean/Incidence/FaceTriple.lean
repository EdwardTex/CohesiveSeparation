import FaceAnchor
import FaceDyadic

namespace FaceTriple
open DeltaFamily FaceBranch FaceShadow FaceCount FaceProduct FaceAnchor Mass Cone
variable {V : Type} {P C : Family V} {D : List V} {E X Z : SetOf V}
  {r s k i : Nat} {G : V → V → Prop}

theorem width (d : Ground D) : bounded D 3 (tour G) := by
  intro X bad
  apply Classical.byContradiction
  intro no
  let O := fun _ : V => False
  have zero : num D O = 0 := by simp [num,MoonBound.inside,O]
  have t (x y z) (a : X x) (b : X y) (c : X z) :
      tour G (put (put (put O x) y) z) := by
    apply Classical.byContradiction
    intro f
    refine no ⟨_,?_,?_,f⟩
    · have := FaceDyadic.insertBound d O x
      have := FaceDyadic.insertBound d (put O x) y
      have := FaceDyadic.insertBound d (put (put O x) y) z
      omega
    rintro u (((g|rfl)|rfl)|rfl)
    · exact g.elim
    · exact a
    · exact b
    exact c
  exact bad ⟨fun x y a b => (t x y y a b b).1 _ _ (.inl (.inl (.inr rfl))) (.inr rfl),
    fun x y z a b c => (t x y z a b c).2 _ _ _ (.inl (.inl (.inr rfl)))
      (.inl (.inr rfl)) (.inr rfl)⟩

theorem directed (d : Ground D) (cap : top (tour G) D s) (rs : r ≤ s)
    (k2 : 2 ≤ k) (edit : num D E = 2) (g : gain (tour G) D E r s k) :
    Many (rate 2 (r+1-2)) (birth (tour G) E) := by
  obtain ⟨C,⟨W,c⟩,a,t⟩ := extract down g
  have y := growBounded d down (width d) cap (by decide) rs k2
    (fun _ q => (a _ q).2) t (reflSub E) ⟨W,c,(a W c).1⟩
  rw [edit] at y
  exact BlockTools.mono (fun _ u => birthIff.mpr
    ⟨cap _ (a _ u.1).2.1 (a _ u.1).2.2,u.2⟩) y

/-- Four rows cannot cover a conflict of width three when each of
    its points occurs at least three times. -/
theorem five (d : Ground D) (small : num D Z ≤ 3)
    (miss : ∀ W, C W → ∃ x, Z x ∧ ¬W x) (nonempty : ∃ W, C W)
    (freq : ∀ x, Z x → Many 3 (fun W => C W ∧ W x)) : Many 5 C := by
  apply Classical.byContradiction
  intro no
  obtain ⟨W,c⟩ := nonempty
  obtain ⟨x,z,b⟩ := miss _ c
  have four : Many 4 C :=
    BlockTools.mono (fun _ q => q.elim (fun e => e.symm ▸ c) And.left)
      (BlockTools.addOne W (freq x z) (fun q => b q.2))
  have h : Many 4 Z := by
    apply mapMany (fun T v => C T ∧ Z v ∧ ¬T v) _ _ four
    · intro T f
      obtain ⟨v,l,j⟩ := miss T f
      exact ⟨v,l,f,l,j⟩
    rintro A B v ⟨a,l,i⟩ ⟨b,_,j⟩
    apply Classical.byContradiction
    intro neq
    have y := BlockTools.addOne A (freq v l) (fun f => i f.2)
    have t := BlockTools.addOne B y (fun g => g.elim (fun e => neq e.symm) (fun e => j e.2))
    apply no
    apply BlockTools.mono _ t
    rintro T (rfl|rfl|f)
    · exact b
    · exact a
    exact f.1
  have ne : 4 ≤ num D Z := BlockTools.bound (xs:=MoonBound.inside D Z)
    h (fun v t => Mass.mem.mpr ⟨d.all v,t⟩)
  omega

def price : Nat → Nat
  | 0 => 3
  | 1 => 5
  | i+2 => 3*price i

theorem values (n : Nat) :
    price (2*n) = 3*3^n ∧ price (2*n+1) = 5*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_succ',show 2*n+2+1=2*n+1+2 by omega,price,price,ih.1,ih.2,
      Nat.mul_left_comm 3 5]
    exact ⟨rfl,rfl⟩

theorem binaryCost (n : Nat) : price (n+1) ≤ 2*price n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => decide
    | n+2 =>
      rw [show n+2+1=n+1+2 by omega,price,price,Nat.mul_left_comm 2 3]
      exact Nat.mul_le_mul_left 3 (ih _ (by omega : n < n+2))

theorem pos (n : Nat) : 0 < price n := by
  obtain ⟨a,b⟩ := values (n/2)
  have g := Nat.mod_add_div n 2
  have m := Nat.mod_lt n (by decide : 0 < 2)
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · rw [e,a]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  rw [e,b]
  exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem tree (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E X) (occ : occurs C X) (len : num D X + i = r) :
    Many (price i) (fun W => C W ∧ sub X W) := by
  induction i using Nat.strongRecOn generalizing X with
  | ind i ih =>
    have ext (Y : SetOf V) (a : sub X Y) (t : occurs C Y) (n : num D Y ≤ r) :
        Many 3 (fun W => C W ∧ sub Y W) := by
      obtain ⟨W,c,u⟩ := t
      obtain ⟨T,l,m,b⟩ := fill d u n ((good _ c).2.symm ▸ rs)
      exact BlockTools.mono (fun _ f => ⟨f.1,comp l f.2⟩)
        (BlockTools.weaken k3 (rel W c _ (comp (comp e a) l) m b))
    have many := ext X (reflSub _) occ (by omega)
    by_cases done : i = 0
    · subst i; exact many
    obtain ⟨Z,l,m,b,t⟩ := smallObstruction d herP widthP cap good
      (BlockTools.weaken (by decide : 2 ≤ 3) many)
    have miss (W) (p : C W ∧ sub X W) : ∃ v, Z v ∧ ¬W v := by
      apply Classical.byContradiction
      intro no
      exact b ⟨_,p.1,fun x q => q.elim (p.2 x)
        (fun j => Classical.byContradiction fun f => no ⟨_,j,f⟩)⟩
    by_cases one : i = 1
    · subst i
      apply five d m miss occ
      intro v a
      have h : num D (drop Z v)+1 = num D Z :=
        FrozenBound.minus d.nd _ _ (d.all v) a
      obtain ⟨w,g⟩ := List.exists_mem_of_length_pos
        (show 0 < (MoonBound.inside D (drop Z v)).length from (by
          change 0 < num D (drop Z v); omega))
      obtain ⟨j,ne⟩ := (Mass.mem.mp g).2
      obtain ⟨W,c,u⟩ := (t _ j).1
      have y : sub (put X v) W :=
        fun _ q => q.elim (fun x => u _ (.inl x))
          (fun eq => eq.symm ▸ u v (.inr ⟨a,Ne.symm ne⟩))
      have h' := ext (put X v) (fun _ o => .inl o) ⟨_,c,y⟩
        (Nat.le_trans (FaceDyadic.insertBound d X v) (by omega))
      exact BlockTools.mono (fun _ f => ⟨⟨f.1,fun _ o => f.2 _ (.inl o)⟩,f.2 _ (.inr rfl)⟩) h'
    obtain ⟨f,u,v⟩ := enumerate d Z
    let A := fun j => union X (drop Z (f j))
    let Q := fun j W => C W ∧ sub (A j) W
    let n := i - (num D Z-1)
    have children (j) : Many (price n) (Q j) :=
      ih n (by dsimp [n]; omega) (fun _ y => .inl (e _ y)) (t _ (u j)).1
        (by rw [(t _ (u j)).2]; dsimp [n]; omega)
    have dis (a j W) (p : Q a W) (q : Q j W) : a = j := by
      apply v
      apply Classical.byContradiction
      intro ne
      apply b
      refine ⟨W,p.1,?_⟩
      rintro x (g|g)
      · exact p.2 _ (.inl g)
      by_cases w : x = f a
      · exact q.2 _ (.inr ⟨g,fun z => ne (w.symm.trans z)⟩)
      exact p.2 _ (.inr ⟨g,w⟩)
    have le : price i ≤ num D Z*price n := by
      dsimp [n]
      rcases (show num D Z=2 ∨ num D Z=3 by omega) with a|a
      · rw [a,show i = i-(2-1)+1 by omega]
        simpa using binaryCost (i-1)
      rw [a]
      exact Nat.le_of_eq (by conv => lhs; rw [show i=i-(3-1)+2 by omega,price])
    apply BlockTools.mono _ (BlockTools.weaken le (multiply (Q:=Q) (pos _) children dis))
    rintro W ⟨j,c,y⟩
    exact ⟨c,fun _ o => y _ (.inl o)⟩

theorem three (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k) (le : num D E ≤ r)
    (g : gain P D E r s k) : Many (price (r-num D E)) (birth P E) := by
  obtain ⟨C,⟨W,c⟩,a,t⟩ := extract herP g
  have y := tree d herP widthP cap rs k3
    (fun _ q => (a _ q).2) t (reflSub E) ⟨W,c,(a W c).1⟩
    (by omega : num D E + (r-num D E) = r)
  exact BlockTools.mono (fun _ u => birthIff.mpr
    ⟨cap _ (a _ u.1).2.1 (a _ u.1).2.2,u.2⟩) y
end FaceTriple
