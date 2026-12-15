import ColorCount

namespace ColorLayer
open DeltaFamily ColorCount Cone
open scoped Classical
variable {V I J : Type}

structure Model (V I J : Type) where
  D : List V
  c : V → I
  r : I → Nat
  s : J → I → Nat
  k : J → Nat

variable {P : Family V} {E X Y F W : SetOf V} {L : List (SetOf V)} {j : J}
variable (M : Model V I J)

def obj (X : SetOf V) := shape M.D M.c X M.r
def wit (j : J) (W : SetOf V) := shape M.D M.c W (M.s j)
def fits (F X : SetOf V) := ∀ j, room M.D M.c (M.s j) (M.k j) F X

def active (P S : Family V) (j : J) (W : SetOf V) :=
  P W ∧ wit M j W ∧ ∀ Y, obj M Y → sub Y W → S Y

def enough (P S : Family V) (X : SetOf V) :=
  ∀ j, Many (M.k j) (fun W => sub X W ∧ active M P S j W)

def good (P S : Family V) :=
  ∀ X, S X → P X ∧ obj M X ∧ enough M P S X

def live (P : Family V) (X : SetOf V) := ∃ S, good M P S ∧ S X

def separates (P : Family V) (E : SetOf V) :=
  ∀ j W, P W → wit M j W → sub E W →
    ∃ X, sub E X ∧ sub X W ∧ obj M X ∧ ∀ F, birth P E F → sub X F → sub W F

def budget (E : SetOf V) (b : Nat) :=
  ∀ j i, M.r i < M.s j i → size M.D M.c E i + b ≤ M.r i + 1

variable {M}

theorem small (d : FaceCount.Ground M.D) (h : hereditary P)
    (rs : ∀ j i, M.r i ≤ M.s j i)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (low : budget M E L.length) :
    separates M P E := by
  intro j W p n e
  obtain ⟨m,i⟩ := NetDelta.complete h d.all p
  have a := (cover _).mp (birthIff.mpr ⟨m,comp e i⟩)
  obtain ⟨A,b,t,f,u⟩ := FaceBarrier.hit d e (L.erase (PrefixEnum.greedy P M.D W))
  have l := List.length_erase_of_mem a
  have z := List.length_pos_of_mem a
  have limit : ∀ v, size M.D M.c A v ≤ M.r v := by
    intro v
    by_cases g : M.r v < M.s j v
    · have c := low j v g
      have q := FaceCount.splitSize M.D b
      have r : size M.D M.c (FaceCount.rest A E) v ≤ Mass.num M.D (FaceCount.rest A E) :=
        Mass.mono _ (fun _ _ w => w.1)
      rw [ColorCount.split M.D M.c b]
      omega
    · exact Nat.le_trans (less (D:=M.D) (c:=M.c) t v)
        (by rw [show size M.D M.c W v = M.s j v from n v]; omega)
  obtain ⟨X,q,v,r⟩ := complete d t limit
    (fun k => Nat.le_trans (rs j k) (Nat.le_of_eq (n k).symm))
  refine ⟨X,comp b q,v,r,?_⟩
  intro F y x
  by_cases w : F = PrefixEnum.greedy P M.D W
  · exact w.symm ▸ i
  exact u F ((List.mem_erase_of_ne w).mpr ((cover _).mp y)) (comp q x)

theorem mapEnough {S T Q : Family V} (a : enough M P S X)
    (p : ∀ W, P W → Q W) (b : ∀ Y, S Y → T Y) : enough M Q T X :=
  fun j => BlockTools.mono (fun _ u =>
    ⟨u.1,p _ u.2.1,u.2.2.1,fun Y n m => b _ (u.2.2.2 Y n m)⟩) (a j)

theorem greatest : good M P (live M P) := by
  rintro X ⟨S,g,p⟩
  obtain ⟨a,b,c⟩ := g _ p
  exact ⟨a,b,mapEnough c (fun _ h => h) (fun _ t => ⟨S,g,t⟩)⟩

theorem lift (a : live M (old P E) X) : live M P X := by
  obtain ⟨S,g,p⟩ := a
  exact ⟨S,fun Y t => ⟨(g Y t).1.1,(g Y t).2.1,
    mapEnough (g Y t).2.2 (fun _ h => h.1) (fun _ h => h)⟩,p⟩

theorem move (d : FaceCount.Ground M.D) {B : SetOf V} (a : obj M X)
    (b : obj M Y) (x : sub X F) (y : sub Y B) (l : le M.D M.c F B)
    (f : fits M F X) : fits M B Y :=
  fun j => transport d x y a b l (f j)

theorem block (d : FaceCount.Ground M.D) (h : hereditary P) (p : P F)
    (x : sub X F) (n : obj M X) (f : fits M F X) : live M P X := by
  refine ⟨fun Y => sub Y F ∧ obj M Y,?_,x,n⟩
  rintro Y ⟨a,b⟩
  have u := move d n b x a (less (reflSub _)) f
  exact ⟨h _ _ a p,b,fun j => BlockTools.mono (fun _ q =>
    ⟨q.1,h _ _ q.2.1 p,q.2.2,fun _ t i => ⟨comp i q.2.1,t⟩⟩) (u j)⟩

/-- Descent may change the type of the witness. The terminal facet
    must meet every demand simultaneously. -/
theorem descend (h : hereditary P) (d : FaceCount.Ground M.D)
    (cover : ∀ F, birth P E F ↔ F ∈ L) (sep : separates M P E)
    {W : SetOf V} {j : J} (a : active M P (live M P) j W) (e : sub E W) :
    ∃ F X, birth P E F ∧ sub W F ∧ sub X F ∧ obj M X ∧ fits M F X := by
  obtain ⟨X,b,c,n,t⟩ := sep j W a.1 a.2.1 e
  obtain ⟨m,i⟩ := NetDelta.complete h d.all a.1
  let F := PrefixEnum.greedy P M.D W
  have y : birth P E F := birthIff.mpr ⟨m,comp e i⟩
  by_cases bad : ∃ l U, sub X U ∧ active M P (live M P) l U ∧ ¬sub U F
  · obtain ⟨l,U,v,u,f⟩ := bad
    have dec : Mass.num L (sub U) + 1 ≤ Mass.num L (sub W) :=
      Mass.strict ((cover F).mp y) i f (fun T z g => t T ((cover T).mpr z) (comp v g))
    obtain ⟨T,Y,o,w,q,r,g⟩ := descend h d cover sep u (comp b v)
    exact ⟨T,Y,o,t T o (comp v w),q,r,g⟩
  · refine ⟨F,X,y,i,comp c i,n,fun l => BlockTools.mono ?_ ((greatest _ (a.2.2 X n c)).2.2 l)⟩
    intro U u
    exact ⟨u.1,Classical.byContradiction (fun z => bad ⟨l,U,u.1,u.2,z⟩),u.2.2.1⟩
termination_by Mass.num L (sub W)
end ColorLayer
