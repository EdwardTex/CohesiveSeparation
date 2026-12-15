import FaceSlice

namespace FaceMass
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice Cone
open Mass (num)
open scoped Classical
variable {V W : Type} {D : List V} {Ω : List (SetOf V)} {C R F : Family V}
  {X A : SetOf V} {x : V} {j n a : Nat}

theorem clean (L : List V) : ∃ K : List V, K.Nodup ∧ ∀ x, x ∈ L → x ∈ K := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons x L ih =>
    obtain ⟨K,d,h⟩ := ih
    by_cases b : x ∈ K
    · exact ⟨K,d,fun _ i => (List.mem_cons.mp i).elim (fun e => e.symm ▸ b) (h _)⟩
    exact ⟨x::K,List.nodup_cons.mpr ⟨b,d⟩,fun _ i => List.mem_cons.mpr
      ((List.mem_cons.mp i).imp_right (h _))⟩

theorem ground (g : Ground D) : ∃ Ω : List (SetOf V), Ground Ω := by
  obtain ⟨K,d,h⟩ := clean ((FaceCycles.subsets D).map (fun L x => x ∈ L))
  refine ⟨K,d,fun X => h _ (List.mem_map.mpr ⟨_,FaceCycles.subset D X,?_⟩)⟩
  funext x; simp [g.all]

theorem many (g : Ground D) {P : SetOf V} : Many n P ↔ n ≤ num D P :=
  ⟨fun m => BlockTools.bound (xs:=MoonBound.inside D P) m (fun _ i => Mass.mem.mpr ⟨g.all _,i⟩),
    fun l => BlockTools.weaken l (enumerate g P)⟩

theorem eq (g : Ground D) {P : SetOf V} (l : UniformChange.size n P) : num D P=n := by
  have m := (many g).mp l.1
  have h : ¬n+1 ≤ num D P := fun b => l.2 ((many g).mpr b)
  omega

theorem cells (g : Ground D) (o : Ground Ω) (A : SetOf V) (j : Nat) :
    num Ω (layer D A j) = bin (num D A) j := eq o (count g A j)

def sum : List V → (V → Nat) → Nat
  | [], _ => 0
  | x::L, f => f x + sum L f

theorem sumAdd (D : List V) (f h : V → Nat) :
    sum D (fun x => f x + h x) = sum D f + sum D h := by
  induction D with
  | nil => rfl
  | cons x L ih => simp only [sum,ih]; omega

theorem compare {f h : V → Nat} (le : ∀ x, f x ≤ h x) : sum D f ≤ sum D h := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x L ih => exact Nat.add_le_add (le x) ih

theorem scale (D : List V) (b : Nat) (f : V → Nat) :
    sum D (fun x => f x*b)=sum D f*b := by
  induction D with
  | nil => simp [sum]
  | cons x L ih => simp only [sum,ih,Nat.add_mul]

theorem indicator (D : List V) (P : SetOf V) :
    sum D (fun x => if P x then 1 else 0)=num D P := by
  induction D with
  | nil => rfl
  | cons x L ih =>
    rw [sum,ih]
    by_cases b : P x <;> simp [num,MoonBound.inside,b,Nat.add_comm]

theorem flip (D : List V) (L : List W) (f : V → W → Nat) :
    sum D (fun x => sum L (f x))=sum L (fun y => sum D (fun x => f x y)) := by
  induction D with
  | nil =>
    have z : sum L (fun _ => 0) = 0 := by induction L <;> simp_all only [sum,Nat.zero_add]
    exact z.symm
  | cons x D ih => rw [sum,ih]; simp only [sum]; exact (sumAdd L (f x) (fun y => sum D (fun v => f v y))).symm

def pin (C : Family V) (x : V) := fun W => C W ∧ W x
def step (C : Family V) (X : SetOf V) (x : V) := fun W => C W ∧ W x ∧ ¬X x
def fixed (D : List V) (C : Family V) (X : SetOf V) (j : Nat) :=
  ∀ W, C W → sub X W ∧ num D W=num D X+j

theorem balance (D : List V) (Ω : List (SetOf V)) (l : fixed D C X j) :
    sum D (fun x => num Ω (step C X x)) = num Ω C * j := by
  let f := fun (x : V) (W : SetOf V) => if step C X x W then 1 else 0
  have e (W) : sum D (fun x => f x W) = (if C W then 1 else 0)*j := by
    rw [show (fun x => f x W) = (fun x => if (fun y => step C X y W) x then 1 else 0) from rfl,
      indicator]
    by_cases u : C W
    · have r : (fun y => step C X y W)=rest W X := by funext y; simp [step,u,rest]
      have z := splitSize D (l _ u).1
      rw [r,if_pos u,Nat.one_mul]
      have := (l _ u).2
      omega
    simp [step,u,num,MoonBound.inside]
  have k (x) : num Ω (step C X x)=sum Ω (f x) := (indicator _ _).symm
  rw [funext k,flip,funext e,scale,indicator]

theorem transfer (D : List V) (Ω : List (SetOf V)) (l : fixed D C X j)
    (a : ∀ x, A x → b ≤ num Ω (pin C x)) (u : ∀ x, A x → ¬X x) :
    num D A * b ≤ num Ω C * j := by
  rw [← balance D Ω l,← indicator D A,← scale]
  apply compare
  intro x
  by_cases p : A x
  · rw [if_pos p,Nat.one_mul]
    exact Nat.le_trans (a _ p) (Mass.mono Ω (fun _ _ t => ⟨t.1,t.2,u _ p⟩))
  simp [p]

theorem next (g : Ground D) (l : fixed D C X (j+1)) (n : ¬X x) :
    fixed D (pin C x) (put X x) j := by
  rintro W ⟨p,i⟩
  exact ⟨fun _ t => t.elim ((l _ p).1 _) (fun e => e.symm ▸ i),
    by rw [plus g _ n,(l _ p).2]; omega⟩
end FaceMass
