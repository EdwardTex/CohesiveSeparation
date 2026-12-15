import FaceShadowSize

namespace FaceFront
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceSlope Cone
open FaceCube (used)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {X : SetOf V} {d q k a b n : Nat} {x : V}

structure Node (D : List V) (C : Family V) (X : SetOf V) (d q k : Nat) : Prop where
  sup : Supported D C d k
  len : fixed D C X (d+q)

def free (C : Family V) (X : SetOf V) := rest (used C) X

theorem start (g : Ground D) (l : limit D (d+q) F) (hk : 2 ≤ k)
    (c : cert D d (d+q) k F) :
    ∃ C, Node D C (FaceBlocks.nil V) d q k ∧ ∀ W, C W → maximal F W ∧ num D W=d+q := by
  obtain ⟨C,s,u⟩ := FaceJump.unpack g l hk c
  exact ⟨C,⟨s,fun _ i => ⟨fun _ t => t.elim,by rw [FaceBlocks.zero,Nat.zero_add]; exact (u _ i).2⟩⟩,u⟩

theorem shrink (s : Node D C X (d+1) q k) (i : free C X x) :
    Node D (pin C x) (put X x) d q k := by
  have l := s.len
  rw [show d+1+q=d+q+1 by omega] at l
  exact ⟨descend s.sup i.1,FaceMass.next s.sup.g l i.2⟩

theorem rows (s : Node D C X d q k) : Many k C := by
  obtain ⟨W,u⟩ := s.sup.ne
  exact BlockTools.mono (fun _ t => t.1) (s.sup.rows (FaceBlocks.nil _) ⟨_,u,fun _ i => i.elim⟩
    (by rw [FaceBlocks.zero]; omega))

theorem vertices (s : Node D C X d q k) (h : bin (q+a-1) q < k) :
    d+q+a ≤ num D (free C X) := by
  induction d generalizing C X with
  | zero =>
    have v : Many k (layer D (free C X) q) := by
      apply mapMany (fun W T => C W ∧ rest W X=T) _ _ (rows s)
      · intro W t
        have l := splitSize D (s.len _ t).1
        have := (s.len _ t).2
        exact ⟨_,⟨fun _ j => ⟨⟨_,t,j.1⟩,j.2⟩,by omega⟩,t,rfl⟩
      rintro W U T ⟨t,rfl⟩ ⟨u,i⟩
      rw [← attach (s.len _ u).1,i,attach (s.len _ t).1]
    have b := upper (count s.sup.g (free C X) q).2 v
    by_cases z : 0+q+a ≤ num D (free C X)
    · exact z
    have := FaceSlice.mono q (show num D (free C X) ≤ q+a-1 by omega)
    omega
  | succ d ih =>
    obtain ⟨W,t⟩ := s.sup.ne
    obtain ⟨x,j,e⟩ := gap (D:=D) (A:=X) (B:=W) (by rw [(s.len _ t).2]; omega)
    have b := ih (shrink s (x:=x) ⟨⟨_,t,j⟩,e⟩)
    have r : num D (free (pin C x) (put X x))+1 ≤ num D (free C X) := by
      apply Mass.strict (s.sup.g.all x) ⟨⟨_,t,j⟩,e⟩ (fun p => p.2 (.inr rfl))
      rintro y _ ⟨⟨T,u,v⟩,n⟩
      exact ⟨⟨_,u.1,v⟩,fun i => n (.inl i)⟩
    omega

/-- A threshold just above bin(q+a-1,q) forces q+a available points at
    the leaves. Keep the ceiling at each descent, including partial tiers. -/
def budget (a q k : Nat) : Nat → Nat
  | 0 => k
  | d+1 => ((d+1+q+a)*budget a q k d+(d+q))/(d+1+q)

theorem pay (Ω : List (SetOf V)) (s : Node D C X (d+1) q k)
    (l : ∀ x, free C X x → b ≤ num Ω (pin C x)) :
    num D (free C X)*b ≤ num Ω C*(d+1+q) :=
  FaceMass.transfer D Ω s.len l (fun _ i => i.2)

theorem recurrence (o : Ground Ω) (s : Node D C X d q k) (h : bin (q+a-1) q < k) :
    budget a q k d ≤ num Ω C := by
  induction d generalizing C X with
  | zero => exact (many o).mp (rows s)
  | succ d ih =>
    have b := pay Ω s (fun _ i => ih (shrink s i))
    have z := Nat.le_trans (Nat.mul_le_mul_right _ (vertices s h)) b
    rw [budget,Nat.div_le_iff_le_mul (by omega)]
    omega

theorem shift (j a : Nat) : bin (j+1+a) (j+1)*(j+1)=(j+1+a)*bin (j+a) j := by
  rw [show j+1+a=j+a+1 by omega,ratio]

theorem full (o : Ground Ω) (s : Node D C X d q k) (h : bin (q+a-1) q < k)
    (l : bin (q+a) q ≤ k) : bin (d+q+a) (d+q) ≤ num Ω C := by
  induction d generalizing C X with
  | zero => rw [Nat.zero_add]; exact Nat.le_trans l ((many o).mp (rows s))
  | succ d ih =>
    have b := pay Ω s (fun _ i => ih (shrink s i))
    have z := Nat.le_trans (Nat.mul_le_mul_right _ (vertices s h)) b
    rw [show d+1+q=d+q+1 by omega] at z ⊢
    exact Nat.le_of_mul_le_mul_right (by rw [shift]; exact z) (Nat.succ_pos _)

theorem strict (hq : 1 ≤ q) (ha : 1 ≤ a) : bin (q+a-1) q < bin (q+a) q := by
  cases q with
  | zero => omega
  | succ q =>
    have z := pos (show q ≤ q+1+a-1 by omega)
    conv => rhs; rw [show q+1+a=q+1+a-1+1 by omega,bin]
    omega
end FaceFront
