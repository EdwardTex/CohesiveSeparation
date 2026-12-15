import FaceWidthPort

namespace FaceSlope
open DeltaFamily FaceCount FaceProduct FaceBranch FaceDeficit FaceRows FaceCritical Cone
open FaceCube (used join)
open Mass (num)
variable {V : Type} {D : List V} {C P : Family V} {X Y Z W E : SetOf V}
  {d k n q w : Nat} {x : V}

structure Supported (D : List V) (C : Family V) (d k : Nat) : Prop where
  g : Ground D
  hk : 2 ≤ k
  ne : ∃ W, C W
  anti : ∀ W U, C W → C U → sub W U → W=U
  rows : ∀ X, occurs C X → num D X ≤ d → Many k (fun W => C W ∧ sub X W)

theorem descend (s : Supported D C (d+1) k) (u : used C x) :
    Supported D (fun W => C W ∧ W x) d k := by
  refine ⟨s.g,s.hk,u,fun _ _ a b => s.anti _ _ a.1 b.1,?_⟩
  rintro X ⟨W,⟨t,i⟩,l⟩ a
  have z := FaceDyadic.insertBound s.g X x
  have m := s.rows (put X x) ⟨_,t,fun _ r => r.elim (l _) (fun j => j.symm ▸ i)⟩ (by omega)
  exact BlockTools.mono (fun _ b => ⟨⟨b.1,b.2 _ (.inr rfl)⟩,fun _ j => b.2 _ (.inl j)⟩) m

theorem linear (s : Supported D C d k) (occ : occurs C X) (le : num D X+n ≤ d) :
    Many (n+k) (fun W => C W ∧ sub X W) := by
  induction n generalizing X with
  | zero => rw [Nat.zero_add]; exact s.rows _ occ le
  | succ n ih =>
    obtain ⟨A,B,⟨p,i⟩,⟨q,j⟩,ne⟩ := HubTruss.pair (BlockTools.weaken s.hk (s.rows X occ (by omega)))
    have ex : ∃ x, A x ∧ ¬B x := by
      apply Classical.byContradiction
      exact fun l => ne (s.anti _ _ p q (fun _ t => Classical.byContradiction fun f => l ⟨_,t,f⟩))
    obtain ⟨x,u,v⟩ := ex
    have m := ih (X:=put X x) ⟨_,p,fun _ a => a.elim (i _) (fun t => t.symm ▸ u)⟩
      (by rw [plus s.g X (fun l => v (j _ l))]; omega)
    rw [show n+1+k=n+k+1 by omega]
    apply BlockTools.mono _ (BlockTools.addOne B m (fun t => v (t.2 _ (.inr rfl))))
    rintro U (rfl|t)
    · exact ⟨q,j⟩
    exact ⟨t.1,fun _ a => t.2 _ (.inl a)⟩

theorem basic (s : Supported D C d k) : Many (d+k) C := by
  obtain ⟨W,t⟩ := s.ne
  have z : num D (fun _ : V => False)=0 := by simp [num,MoonBound.inside]
  exact BlockTools.mono (fun _ t => t.1) (linear s (X:=fun _ => False) ⟨_,t,fun _ i => i.elim⟩
    (by omega))

theorem small (s : Supported D C d k) (t : minimal C Z) (l : 2 ≤ num D Z)
    (a : num D Z ≤ d+1) : Many (2*d+2*k-2) C := by
  let n := d+1-num D Z
  have hk := s.hk
  have each (x) (j : Z x) : Many (n+k) (single C Z x) :=
    linear s (t.2 _ j) (by have := minus s.g j; dsimp [n]; omega)
  have eq : n+num D Z=d+1 := by dsimp [n]; omega
  have z := Nat.mul_le_mul_right (n+k-2) l
  rw [Nat.mul_sub,Nat.mul_sub] at z
  have m := Nat.mul_le_mul_left (num D Z) (show 2 ≤ n+k by omega)
  exact BlockTools.weaken (by omega) (total s.g t.1 (by omega) each)

/-- Unless some column of a missing set misses two rows, the rows inject
    into that missing set. -/
theorem twice (s : Supported D C d k) (t : minimal C Z) (a : num D Z < d+k) :
    ∃ x, Z x ∧ Many 2 (fun W => C W ∧ ¬W x) := by
  apply Classical.byContradiction
  intro n
  have m : Many (d+k) Z := by
    apply mapMany (fun W x => C W ∧ Z x ∧ ¬W x) _ _ (basic s)
    · intro W w
      apply Classical.byContradiction
      intro no
      exact t.1 ⟨_,w,fun x j => Classical.byContradiction fun i => no ⟨x,j,w,j,i⟩⟩
    rintro W U x ⟨w,j,i⟩ ⟨u,_,l⟩
    apply Classical.byContradiction
    intro ne
    have one : Many 1 (fun T => T=U) := ⟨fun _ => U,fun _ => rfl,fun _ _ _ => by omega⟩
    refine n ⟨x,j,BlockTools.mono ?_ (BlockTools.addOne W one ne)⟩
    rintro T (rfl|rfl)
    · exact ⟨w,i⟩
    exact ⟨u,l⟩
  exact Nat.not_le.mpr a (BlockTools.bound (xs:=MoonBound.inside D Z) m
    (fun _ i => Mass.mem.mpr ⟨s.g.all _,i⟩))

theorem dropMinimal (t : minimal C Z) (i : Z x) :
    minimal (fun W => C W ∧ W x) (drop Z x) := by
  constructor
  · rintro ⟨W,⟨w,l⟩,j⟩
    exact avoid t.1 ⟨w,j⟩ l
  rintro y ⟨h,b⟩
  obtain ⟨W,w,j⟩ := t.2 _ h
  exact ⟨_,⟨w,j _ ⟨i,Ne.symm b⟩⟩,fun _ r => j _ ⟨r.1.1,r.2⟩⟩

theorem point (g : Ground D) (t : minimal C Z) (l : 2 ≤ num D Z) (i : Z x) : used C x := by
  have a := minus g i
  have z : num D (fun _ : V => False)=0 := by simp [num,MoonBound.inside]
  obtain ⟨y,j,_⟩ := gap (D:=D) (A:=fun _ => False) (B:=drop Z x) (by omega)
  obtain ⟨_,w,k⟩ := t.2 _ j.1
  exact ⟨_,w,k _ ⟨i,Ne.symm j.2⟩⟩

theorem doubled (s : Supported D C d k) (t : minimal C Z)
    (l : 2 ≤ num D Z) (a : num D Z < d+k) : Many (2*d+k) C := by
  induction d generalizing C Z with
  | zero => simpa using basic s
  | succ d ih =>
    by_cases b : num D Z ≤ d+1+1
    · exact BlockTools.weaken (by have := s.hk; omega) (small s t l b)
    obtain ⟨x,i,m⟩ := twice s t a
    have j := minus s.g i
    have f := ih (descend s (point s.g t l i)) (dropMinimal t i) (by omega) (by omega)
    rw [show 2*(d+1)+k=2*d+k+2 by omega]
    exact join f m (fun _ p q => q.2 p.2) (fun _ p => p.1) (fun _ p => p.1)
end FaceSlope
