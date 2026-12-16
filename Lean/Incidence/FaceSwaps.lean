import FaceVolume

namespace FaceSwaps
open DeltaFamily FaceCount FaceProduct Cone FaceMean FaceWeight
open FaceMass (sum many)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C F : Family V}
  {a b d k m n r : Nat} {X Y W T : SetOf V} {x y : V}
  {R : SetOf V → V → SetOf V}
open FaceReturns FaceBranch FaceLink
variable {H : SetOf V → V → Family V}

def moves (C : Family V) (W : SetOf V) (x : V) :=
  fun T => C W ∧ W x ∧ C T ∧ ¬T x ∧ sub (drop W x) T

structure Choice (Ω : List (SetOf V)) (C : Family V) (H : SetOf V → V → Family V) (a : Nat) : Prop where
  ok : ∀ W x, sub (H W x) (moves C W x)
  size : ∀ W x, C W → W x → num Ω (H W x)=a

theorem select (g : Ground D) (o : Ground Ω)
    (l : ∀ W, C W → num D W=d+1)
    (u : ∀ W, C W → ∀ X, sub X W → num D X=d → Many (a+1) (rows C X)) :
    ∃ H, Choice Ω C H a := by
  have f (W x) : ∃ A, sub A (moves C W x) ∧ (C W → W x → num Ω A=a) := by
    by_cases i : C W ∧ W x
    case neg => exact ⟨FaceBlocks.nil _,fun _ t => t.elim,fun p j => (i ⟨p,j⟩).elim⟩
    have b : sub (drop W x) W := fun _ t => t.1
    have z : num D (drop W x)=d := by have := FaceRows.minus g i.2; rw [l _ i.1] at this; omega
    have k := (many o).mp (u W i.1 _ b z)
    have j := FaceRows.minus o (Z:=rows C (drop W x)) (x:=W) ⟨i.1,b⟩
    obtain ⟨A,_,y,t⟩ := fill o (r:=a) (A:=FaceBlocks.nil _) (B:=drop (rows C (drop W x)) W)
      (fun _ t => t.elim) (by rw [FaceBlocks.zero]; omega) (by omega)
    refine ⟨A,?_,fun _ _ => t⟩
    intro T h
    obtain ⟨⟨p,v⟩,n⟩ := y T h
    refine ⟨i.1,i.2,p,fun j => n (same g (X:=W) (W:=T) ?_ (by rw [l _ p,l _ i.1])).symm,v⟩
    intro y r
    by_cases e : y=x
    · exact e.symm ▸ j
    exact v y ⟨r,e⟩
  exact ⟨fun W x => Classical.choose (f W x),fun _ _ => (Classical.choose_spec (f _ _)).1,
    fun _ _ => (Classical.choose_spec (f _ _)).2⟩

def incoming (H : SetOf V → V → Family V) (T : SetOf V) (x y : V) :=
  T y ∧ ¬T x ∧ H (put (drop T y) x) x T

theorem shape (g : Ground D) (l : ∀ W, C W → num D W=m) (i : moves C W x T) :
    ∃ y, T y ∧ ¬W y ∧ put (drop T y) x=W := by
  obtain ⟨p,u,q,v,b⟩ := i
  obtain ⟨y,t,n⟩ := gap (D:=D) (A:=drop W x) (B:=T) (by
    have := FaceRows.minus g u; rw [l _ q]; rw [l _ p] at this; omega)
  have h : ¬W y := fun j => n ⟨j,fun e => v (e ▸ t)⟩
  refine ⟨y,t,h,(same g ?_ ?_).symm⟩
  · intro z r
    by_cases e : z=x
    · exact .inr e
    exact .inl ⟨b z ⟨r,e⟩,fun a => h (a ▸ r)⟩
  rw [plus g _ (fun t => v t.1),FaceRows.minus g t,l _ p,l _ q]

theorem fiber (g : Ground D) (o : Ground Ω) (l : ∀ W, C W → num D W=m)
    (h : ∀ W x, sub (H W x) (moves C W x)) (X : SetOf V) (x : V) (T : SetOf V) :
    rank D C (incoming H) X x T =
      num Ω (fun W => tailRows C X x W ∧ H W x T) := by
  apply Nat.le_antisymm
  · apply (many o).mp
    apply mapMany (fun y W => T y ∧ put (drop T y) x=W) _ _
      (enumerate g (back C (incoming H) X x T))
    · rintro y ⟨⟨_,i⟩,⟨j,n,v⟩,p⟩
      have u := h _ _ _ v
      exact ⟨_,⟨⟨⟨u.1,fun z t => .inl ⟨i z t,fun e => p (e ▸ t)⟩⟩,.inr rfl,
        fun t => n (i x t)⟩,v⟩,j,rfl⟩
    rintro y z W ⟨i,rfl⟩ ⟨j,e⟩
    apply Classical.byContradiction
    intro n
    by_cases k : y=x
    · have f : put (drop T y) x z := .inl ⟨j,Ne.symm n⟩
      rw [←e] at f
      exact f.elim (fun u => u.2 rfl) (fun u => n (k.trans u.symm))
    have f : put (drop T z) x y := .inl ⟨i,n⟩
    rw [e] at f
    exact f.elim (fun u => u.2 rfl) k
  apply (many g).mp
  apply mapMany (fun W y => put (drop T y) x=W) _ (fun _ _ _ e t => e.symm.trans t)
    (enumerate o (fun W => tailRows C X x W ∧ H W x T))
  rintro W ⟨⟨⟨p,i⟩,_,n⟩,v⟩
  have u := h _ _ _ v
  obtain ⟨y,j,r,e⟩ := shape g l u
  exact ⟨y,⟨⟨u.2.2.1,fun z t => u.2.2.2.2 z ⟨i z t,fun k => n (k ▸ t)⟩⟩,
    ⟨j,u.2.2.2.1,by rwa [e]⟩,fun t => r (i y t)⟩,e⟩

theorem flow (g : Ground D) (o : Ground Ω) (l : ∀ W, C W → num D W=m)
    (h : Choice Ω C H a) (X : SetOf V) (x : V) :
    sum Ω (rank D C (incoming H) X x)=a*num Ω (tailRows C X x) := by
  let f := fun T W => if tailRows C X x W ∧ H W x T then 1 else 0
  have left (T) : rank D C (incoming H) X x T=sum Ω (f T) :=
    by rw [fiber g o l h.ok X x T,←FaceMass.indicator]; congr 1; funext W; by_cases t : tailRows C X x W ∧ H W x T <;> simp only [f,t,if_true,if_false]
  have right (W) : (sum Ω fun T => f T W)=(if tailRows C X x W then 1 else 0)*a := by
    by_cases t : tailRows C X x W
    · simp only [f,t,true_and,if_true,Nat.one_mul,FaceMass.indicator,h.size W x t.1.1 t.2.1]
    simp only [f,t,false_and,if_false,Nat.zero_mul]
    have e (L : List (SetOf V)) : sum L (fun _ => 0)=0 := by
      induction L <;> simp_all only [sum,Nat.zero_add]
    exact e Ω
  rw [funext left,FaceMass.flip,funext right,FaceMass.scale,FaceMass.indicator,Nat.mul_comm]

theorem width (g : Ground D) (her : hereditary F)
    (w : bounded D (b+1) F) (ok : ∀ W, C W → maximal F W)
    (h : ∀ W x, sub (H W x) (moves C W x)) (T : SetOf V) (x : V) :
    num D (incoming H T x) ≤ b := by
  by_cases e : ∃ y, incoming H T x y
  case neg => rw [empty D (fun y i => e ⟨y,i⟩)]; omega
  obtain ⟨_,_,n,i⟩ := e
  have t := ok T (h _ _ _ i).2.2.1
  have no : ¬F (put T x) := fun z => n (t.2 _ z (fun _ p => .inl p) x (.inr rfl))
  obtain ⟨Z,j,s,p⟩ := w _ no
  have v : Z x := Classical.byContradiction fun q =>
    p (her _ _ (fun _ u => (s _ u).resolve_right (fun r => q (r ▸ u))) t.1)
  have l := FaceRows.minus g v
  have u : sub (incoming H T x) (drop Z x) := by
    rintro y ⟨r,_,m⟩
    refine ⟨?_,fun a => n (a ▸ r)⟩
    apply Classical.byContradiction
    intro f
    apply p (her _ _ _ (ok _ (h _ _ _ m).1).1)
    exact fun _ k => (s _ k).imp_left (fun z => ⟨z,fun a => f (a ▸ k)⟩)
  exact Nat.le_trans (Mass.mono D (fun y _ => u y)) (by omega)

theorem localBound (g : Ground D) (her : hereditary F) (cap : limit D (d+1) F)
    (w : bounded D (b+1) F) (ha : 0 < a) (c : cert D d (d+1) (a+1) F)
    (o : Ground Ω) :
    weight a b ^ (d+1) ≤ num Ω (maximal F)^b := by
  obtain ⟨C,⟨W,i⟩,v,u⟩ := c
  have l (T) (j : C T) := (v T j).2
  have ok (T) (j : C T) := FaceLink.cap g cap T (v T j).1 (l T j)
  obtain ⟨H,h⟩ := select g o l u
  have t : Ledger D Ω C (incoming H) (d+1) a b :=
    ⟨g,o,l,fun _ _ _ j => ⟨j.1,j.2.1⟩,width g her w ok h.ok,flow g o l h⟩
  have z := FaceVolume.bound (n:=d+1) (X:=FaceBlocks.nil V) t
    (by rw [FaceBlocks.zero,Nat.zero_add]) ha
    (Mass.one (o.all W) ⟨i,fun _ j => j.elim⟩)
  exact Nat.le_trans z (Nat.pow_le_pow_left (Mass.mono Ω (fun _ _ j => ok _ j.1)) _)

theorem promotion (g : Ground D) (her : hereditary F) (cap : limit D (d+1) (link F X))
    (w : bounded D (b+1) (link F X)) (ha : 0 < a)
    (c : gain F D X (num D X+d) (num D X+(d+1)) (a+1))
    (o : Ground Ω) :
    weight a b ^ (d+1) ≤ num Ω (birth F X)^b := by
  have h := localBound g (FaceLink.down her) cap w ha (certificate.mp (extract her c)) o
  exact Nat.le_trans h (Nat.pow_le_pow_left ((many o).mp
    (FaceLink.count.mpr (enumerate o (maximal (link F X))))) _)
end FaceSwaps
