import FaceRidge
namespace FaceDirectedRate
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceSwaps FaceReturns
open FaceAnchor (tour)
variable {G : V → V → Prop} {A B : SetOf V} {z : V}
open FaceOrder FaceRidge FaceDouble
open FaceBlocks (nil)
open FaceLink FaceBranch FaceAnchor

theorem rootPower (s : Site D Ω C G m k) {u t : Nat} (low : minimum k u t) :
    u^(num Ω C*m) ≤ FaceCharge.all D Ω (factor Ω C (nil V))^t := by
  have z := order Ω (byClass s low)
  rw [power,regroup s.g s.o,regroup s.g s.o] at z
  have l (W) : mul D (fun x => if C W ∧ W x then u else 1) =
      if C W then (u)^m else 1 := by
    by_cases t : C W
    · simp only [t,true_and,if_true,pick,s.len W t]
    simp [t,ones]
  conv at z =>
    lhs
    rw [transpose D Ω (fun x W => if C W ∧ W x then u else 1),funext l,pick,
      ←Nat.pow_mul,Nat.mul_comm m]
  apply Nat.le_trans z
  apply Nat.pow_le_pow_left
  apply order; intro x; apply order; intro W
  have eq : tailRows C (nil V) x W ↔ C W ∧ W x :=
    ⟨fun i => ⟨i.1.1,i.2.1⟩,fun t => ⟨⟨t.1,fun _ p => p.elim⟩,t.2,fun p => p.elim⟩⟩
  rw [factor]
  by_cases p : C W ∧ W x
  · rw [if_pos p,if_pos (eq.mpr p),baseCost,Nat.mul_left_comm]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (localScore s (nil _) x W))
  rw [if_neg p,if_neg (fun i => p (eq.mp i))]
  exact Nat.le_refl _

theorem root (s : Site D Ω C G m k) :
    (3*k*k)^(num Ω C*m) ≤ FaceCharge.all D Ω (factor Ω C (nil V)) := by
  simpa only [Nat.pow_one] using rootPower s (basic k)

theorem boundPower (s : Site D Ω C G m k) (i : ∃ W, C W) {u t : Nat}
    (low : minimum k u t) : u^m ≤ ((2^m*num Ω C)^2)^t := by
  have v := FaceCharge.bound (n:=m) (X:=nil V) (FaceReveal.charge s)
    (by rw [FaceBlocks.zero,Nat.zero_add])
  have e : rows C (nil V)=C :=
    antisym (fun _ p => p.1) (fun _ p => ⟨p,fun _ t => t.elim⟩)
  rw [e] at v
  have z := Nat.le_trans (rootPower s low) (Nat.pow_le_pow_left v t)
  rw [Nat.mul_comm _ m,Nat.pow_mul,Nat.pow_mul _ 2,←Nat.pow_mul _ _ t,Nat.mul_comm _ t,Nat.pow_mul _ t] at z
  obtain ⟨W,j⟩ := i
  exact cancelPow z (Mass.one (s.o.all W) j)

theorem bound (s : Site D Ω C G m k) (i : ∃ W, C W) :
    (3*k*k)^m ≤ (2^m*num Ω C)^2 := by
  simpa only [Nat.pow_one] using boundPower s i (basic k)

def outside (G : V → V → Prop) (X : SetOf V) (x y : V) :=
  ¬X x ∧ ¬X y ∧ trim G X x y

theorem external (p : maximal (link (tour G) X) W) (j : W z) :
    maximal (tour (outside G X)) W := by
  have q : tour G X := FaceAnchor.down _ _ (fun _ t => .inl t) p.1.2
  have h := (physical q).mp p.1.2
  constructor
  · constructor
    · intro x y i t n
      exact (h.2.1 x y i t n).imp (fun v => ⟨p.1.1 x i,p.1.1 y t,v⟩)
        (fun v => ⟨p.1.1 y t,p.1.1 x i,v⟩)
    exact fun _ _ _ i t l a b => ⟨a.1,b.2.1,h.2.2 _ _ _ i t l a.2.2 b.2.2⟩
  intro Y v u
  have valid (x) (i : Y x) : ¬X x ∧ together G X x x := by
    by_cases e : x=z
    · subst x; exact ⟨p.1.1 z j,h.1 _ j⟩
    rcases v.1 _ _ i (u _ j) e with ⟨a,_,_,T,g,l,r,_⟩|⟨_,a,_,T,g,l,_,r⟩ <;>
      exact ⟨a,T,g,l,r,r⟩
  apply p.2 Y _ u
  exact ⟨fun _ t => (valid _ t).1,(physical q).mpr ⟨fun _ t => (valid _ t).2,
    fun _ _ a b n => (v.1 _ _ a b n).imp (fun t => t.2.2) (fun t => t.2.2),
    fun _ _ _ a b c r t => (v.2 _ _ _ a b c ⟨(valid _ a).1,(valid _ b).1,r⟩ ⟨(valid _ b).1,(valid _ c).1,t⟩).2.2⟩⟩

theorem extractSite (g : Ground D) (o : Ground Ω) (asym : ∀ x y, G x y → ¬G y x)
    (cap : limit D (d+1) (link (tour G) X)) (hk : 2 ≤ k)
    (c : gain (tour G) D X (num D X+d) (num D X+(d+1)) k) :
    ∃ C, Site D Ω C (outside G X) (d+1) k ∧ (∃ W, C W) ∧
      num Ω C ≤ num Ω (birth (tour G) X) := by
  obtain ⟨C,t,u⟩ := FaceJump.unpack g cap hk (certificate.mp (extract FaceAnchor.down c))
  have s : Site D Ω C (outside G X) (d+1) k := by
    refine ⟨g,o,fun _ _ i j => asym _ _ i.2.2.1 j.2.2.1,
      fun _ i => (u _ i).2,?_,?_⟩
    · intro W i
      obtain ⟨z,v,_⟩ := gap (D:=D) (A:=nil V) (B:=W)
        (by rw [FaceBlocks.zero,(u _ i).2]; omega)
      exact external (u _ i).1 v
    intro W i x j
    exact (many o).mp (t.rows _ ⟨W,i,fun _ v => v.1⟩
      (by have h := FaceRows.minus g j; rw [(u _ i).2] at h; omega))
  have le : num Ω C ≤ num Ω (birth (tour G) X) :=
    (many o).mp (FaceLink.count.mpr (BlockTools.mono (fun _ i => (u _ i).1) (enumerate o C)))
  exact ⟨C,s,t.ne,le⟩

theorem promotion (g : Ground D) (o : Ground Ω) (asym : ∀ x y, G x y → ¬G y x)
    (cap : limit D (d+1) (link (tour G) X)) (hk : 2 ≤ k)
    (c : gain (tour G) D X (num D X+d) (num D X+(d+1)) k) :
    (3*k*k)^(d+1) ≤ (2^(d+1)*num Ω (birth (tour G) X))^2 := by
  obtain ⟨C,s,i,le⟩ := extractSite g o asym cap hk c
  exact Nat.le_trans (bound s i) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) _)

theorem discrete (g : Ground D) (o : Ground Ω) (asym : ∀ x y, G x y → ¬G y x)
    (cap : limit D (d+1) (link (tour G) X)) (hk : 2 ≤ k)
    (c : gain (tour G) D X (num D X+d) (num D X+(d+1)) k) :
    FaceInteger.price k^(d+1) ≤ ((2^(d+1)*num Ω (birth (tour G) X))^2)^k := by
  obtain ⟨C,s,i,le⟩ := extractSite g o asym cap hk c
  exact Nat.le_trans (boundPower s i (integer k)) (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) _) _)
end FaceDirectedRate
