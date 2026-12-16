import FacePaley

namespace FaceSeries
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBlocks FaceAnchor Cone
open FacePaley (cost)
open Mass (num)
variable {V W : Type} {D : List V} {L : List W} {R : List (SetOf V)} {S : List (SetOf W)}
  {G : V → V → Prop} {H : W → W → Prop} {m n d q k a b : Nat} {f g h : Nat → Nat}

/-- All arcs between blocks point forward. -/
def series (G : V → V → Prop) (H : W → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => G x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr x, .inr y => H x y

theorem asym (u : ∀ x y, G x y → ¬G y x) (v : ∀ x y, H x y → ¬H y x) :
    ∀ x y, series G H x y → ¬series G H y x := by
  rintro (x|x) (y|y) <;> simp [series]
  · exact u _ _
  exact v _ _

theorem productFamily (u : tour G=faces R) (v : tour H=faces S) :
    tour (series G H)=faces (product R S) := by
  funext X; apply propext
  rw [FaceBlocks.split,←u,←v]
  constructor
  · intro t
    exact ⟨⟨fun x y i j l => t.1 (.inl x) (.inl y) i j (fun e => l (Sum.inl.inj e)),
          fun x y z => t.2 (.inl x) (.inl y) (.inl z)⟩,
      ⟨fun x y i j l => t.1 (.inr x) (.inr y) i j (fun e => l (Sum.inr.inj e)),
          fun x y z => t.2 (.inr x) (.inr y) (.inr z)⟩⟩
  rintro ⟨p,r⟩
  constructor
  · rintro (x|x) (y|y) i j l
    · exact p.1 x y i j (fun e => l (congrArg Sum.inl e))
    · exact .inl trivial
    · exact .inr trivial
    exact r.1 x y i j (fun e => l (congrArg Sum.inr e))
  rintro (x|x) (y|y) (z|z) i j l t s <;> simp only [series] at *
  · exact p.2 x y z i j l t s
  all_goals first | trivial | contradiction | exact r.2 x y z i j l t s

def Build (m a : Nat) (f : Nat → Nat) : Prop :=
  ∃ (V : Type) (D : List V) (G : V → V → Prop) (R : List (SetOf V)),
    R.length ≤ a ∧ Shape D R 3 m f ∧ (∀ x y, G x y → ¬G y x) ∧ tour G=faces R

theorem combine (u : Build m a f) (v : Build n b g)
    (le : ∀ i j, i ≤ m → j ≤ n → h (i+j) ≤ f i * g j) :
    Build (m+n) (a*b) h := by
  obtain ⟨_,D,G,R,l,p,x,y⟩ := u
  obtain ⟨_,L,H,S,r,t,z,w⟩ := v
  exact ⟨_,_,_,_,Nat.le_trans (NetRoute.flat (b:=b) (fun _ _ => by rw [List.length_map]; exact r))
    (Nat.mul_le_mul_right b l),FaceBlocks.pair p t le,asym x z,productFamily y w⟩

theorem independent (t : Nat) (ht : 0 < t) :
    Build 1 t (fun j => if j=0 then t else 1) := by
  let A := List.finRange t
  let arc := fun (_ _ : Fin t) => False
  let point := fun (x : Fin t) => (fun y => y=x)
  let B := A.map point
  have g : Ground A := ground _
  have e : tour arc=faces B := by
    funext X; apply propext
    constructor
    · intro u
      by_cases b : ∃ x, X x
      · obtain ⟨x,i⟩ := b
        exact ⟨_,List.mem_map.mpr ⟨x,g.all _,rfl⟩,fun y j =>
          Classical.byContradiction fun n => (u.1 _ _ j i n).elim id id⟩
      exact ⟨_,List.mem_map.mpr ⟨⟨0,ht⟩,g.all _,rfl⟩,fun _ j => (b ⟨_,j⟩).elim⟩
    rintro ⟨T,i,l⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp i
    exact ⟨fun _ _ a b n => (n ((l _ a : _=x).trans (l _ b : _=x).symm)).elim,
      fun _ _ _ _ _ _ z => z.elim⟩
  refine ⟨_,A,arc,B,by simp [B,A],⟨g,⟨_,List.mem_map.mpr ⟨⟨0,ht⟩,g.all _,rfl⟩⟩,?_,?_,?_⟩,
    fun _ _ i => i.elim,e⟩
  · intro T i
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp i
    exact Nat.le_antisymm (Mass.solo g.nd (fun _ _ j => j)) (Mass.one (g.all x) rfl)
  · rw [←e]; exact FaceTriple.width g
  intro X p
  split
  next h =>
    refine ⟨point,fun i => ⟨List.mem_map.mpr ⟨i,g.all _,rfl⟩,?_⟩,?_⟩
    · intro x j; have := Mass.one (g.all _) j; omega
    intro i j r
    exact (show point j i by rw [←r])
  obtain ⟨T,u⟩ := p
  exact ⟨fun _ => T,fun _ => u,fun a b _ => Fin.ext (by omega)⟩

theorem realize (v : Build (d+q) a f) (hk : k ≤ f d) :
    ∃ (V : Type) (D : List V) (G : V → V → Prop), Ground D ∧
      (∀ x y, G x y → ¬G y x) ∧ limit D (d+q) (tour G) ∧
      cert D d (d+q) k (tour G) ∧ ¬Many (a+1) (maximal (tour G)) := by
  obtain ⟨_,D,G,R,l,p,y,z⟩ := v
  refine ⟨_,D,G,p.grd,y,?_⟩
  rw [z]
  refine ⟨capSize p,support p hk,?_⟩
  intro j
  have := BlockTools.bound (xs:=R) j (fun _ t => maximalRows t)
  omega

theorem shift (n : Nat) : cost (3+n)=21*cost n := by
  rw [FacePaley.cost,FacePaley.cost,show (3+n)/3=n/3+1 by omega,show (3+n)%3=n%3 by omega,Nat.pow_succ']
  ac_rfl

theorem price (i j : Nat) : cost (i+j) ≤ cost i * cost j := by
  by_cases h : i < 3
  · by_cases t : j < 3
    · have p : ∀ a b : Fin 3, cost (a.val+b.val) ≤ cost a.val * cost b.val := by decide
      exact p ⟨i,h⟩ ⟨j,t⟩
    have z := price i (j-3)
    rw [show i+j=3+(i+(j-3)) by omega,shift,show cost j=21*cost (j-3) from
      (by rw [←shift,show 3+(j-3)=j by omega])]
    rw [Nat.mul_left_comm (cost i)]
    exact Nat.mul_le_mul_left _ z
  have z := price (i-3) j
  rw [show i+j=3+(i-3+j) by omega,shift,show cost i=21*cost (i-3) from
    (by rw [←shift,show 3+(i-3)=i by omega]),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ z
termination_by i+j
decreasing_by all_goals omega

def has (m : Nat) := Build m (cost m) (fun j => cost (m-j))

theorem three : has 3 :=
  ⟨_,_,_,_,by decide,FacePaley.shape,FacePaley.asym,FacePaley.family⟩

theorem one : has 1 := by
  have e : (fun j => cost (1-j)) = (fun j => if j=0 then 3 else 1) := by
    funext j; cases j with
    | zero => decide
    | succ j => rw [show 1-(j+1)=0 by omega,if_neg (by omega)]; decide
  rw [has,e]; exact independent 3 (by decide)

theorem append (u : has m) (v : has n) (e : cost (m+n)=cost m * cost n) : has (m+n) := by
  rw [has,e]
  apply combine u v
  intro i j l r
  dsimp only
  rw [show m+n-(i+j)=m-i+(n-j) by omega]
  exact price _ _

theorem build (m : Nat) (p : 0 < m) : has m := by
  by_cases h : m ≤ 3
  · have t : m=1 ∨ m=2 ∨ m=3 := by omega
    rcases t with rfl|rfl|rfl
    · exact one
    · exact append one one (by decide)
    exact three
  have t := append three (build (m-3) (by omega)) (shift _)
  rwa [show 3+(m-3)=m by omega] at t
termination_by m
decreasing_by omega

theorem upper (d : Nat) (p : 0 < q) (l : k ≤ cost q) :
    ∃ (V : Type) (D : List V) (G : V → V → Prop), Ground D ∧
      (∀ x y, G x y → ¬G y x) ∧ limit D (d+q) (tour G) ∧
      cert D d (d+q) k (tour G) ∧ ¬Many (cost (d+q)+1) (maximal (tour G)) :=
  realize (build _ (by omega)) (by rwa [Nat.add_sub_cancel_left])
end FaceSeries
