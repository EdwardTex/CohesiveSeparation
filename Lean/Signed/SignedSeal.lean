import SignedRing

/- A support supplement is visible to ordinary peeling but unusable
   with an upper bound. All inequalities here are on explicit subsets. -/
namespace SignedSeal
open DeltaFamily SilentCore SignedRing
variable {V : Type} {k r : Nat} {p n : Score V} {U S : SetOf V}
def allSites (V : Type) : SetOf V := fun _ => True
def peel (P : SetOf V) (p : Score V) (t : Nat) (x : V) :=
  ∃ S, S x ∧ sub S P ∧ ∀ y, S y → t ≤ p S y
def high (P : SetOf V) (p : Score V) (k : Nat) : SetOf V :=
  fun x => P x ∧ k < p P x

theorem level (h : up p) (a : ∀ x, U x → k ≤ p U x)
    (b : ∀ x, high U p k x → p (high U p k) x ≤ k)
    (x : V) (t : Nat) : peel U p t x ↔ U x ∧ t ≤ k := by
  constructor
  · rintro ⟨T,m,s,l⟩
    refine ⟨s _ m,?_⟩
    apply Nat.le_of_not_lt
    intro e
    have inc : sub T (high U p k) := fun y u =>
      ⟨s _ u,Nat.lt_of_lt_of_le e (Nat.le_trans (l _ u) (h _ _ s y))⟩
    exact Nat.not_le.mpr e (Nat.le_trans (l _ m)
      (Nat.le_trans (h _ _ inc x) (b x (inc x m))))
  · exact fun z => ⟨_,z.1,reflSub _,fun y u => Nat.le_trans z.2 (a y u)⟩

def poison (U : SetOf V) (p n : Score V) (k r : Nat) :=
  ∀ x, ¬U x → ∃ T y, T y ∧ r < n T y ∧
    ∀ z, T z → Path (forces p k (allSites V)) x z

theorem strip (h : up p) (g : up n) (a : poison U p n k r)
    (m : meets p n k r S) : sub S U := by
  intro x sx
  apply Classical.byContradiction
  intro e
  obtain ⟨T,y,i,v,t⟩ := a x e
  have j : sub T S := fun z d =>
    follow h (fun _ _ => trivial) (fun w u => (m w u).1) sx (t _ d)
  exact Nat.not_le.mpr v (Nat.le_trans (g _ _ j y) (m y (j y i)).2)

def lift {U : SetOf V} (A : SetOf (Subtype U)) : SetOf V :=
  fun x => ∃ u : U x, A ⟨x,u⟩
def cut (U : SetOf V) (S : SetOf V) : SetOf (Subtype U) := fun x => S x.val
def score (U : SetOf V) (p : Score V) : Score (Subtype U) := fun A x => p (lift A) x.val

theorem inc {A B : SetOf (Subtype U)} : sub (lift A) (lift B) ↔ sub A B := by
  constructor
  · rintro s ⟨x,h⟩ m
    exact (s x ⟨h,m⟩).elim fun _ y => y
  · exact fun s _ h => h.elim fun u m => ⟨u,s _ m⟩

theorem back (h : sub S U) : lift (cut U S) = S := by
  funext x; apply propext
  exact ⟨fun ⟨_,a⟩ => a,fun a => ⟨h x a,a⟩⟩

theorem transport {F : Family V} {G : Family (Subtype U)}
    (s : ∀ S, F S → sub S U) (q : ∀ A, F (lift A) ↔ G A) (A : SetOf (Subtype U)) :
    maximal F (lift A) ↔ maximal G A := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨(q _).mp m,fun B b d => inc.mp (h _ ((q _).mpr b) (inc.mpr d))⟩
  · rintro ⟨m,h⟩
    refine ⟨(q _).mpr m,?_⟩
    intro T b d
    have e := back (s _ b)
    rw [←e] at b d ⊢
    exact inc.mpr (h _ ((q _).mp b) (inc.mp d))

theorem restrict (U : SetOf V) (A : SetOf (Subtype U)) :
    meets p n k r (lift A) ↔ meets (score U p) (score U n) k r A := by
  constructor
  · exact fun m x u => m x.val ⟨x.property,u⟩
  · rintro m x ⟨u,v⟩
    exact m ⟨x,u⟩ v

/- One indispensable site z, either the missing edge itself (Truss)
   or one endpoint of the missing positive edge (Core). -/
structure Edit (U : SetOf V) (p n : Score V) (k r : Nat)
    (z : Subtype U) (P : SetOf V) (q : Score V) : Prop where
  increasing : up p
  negative : up n
  dead : poison U p n k r
  weaker : ∀ A x, q A x ≤ p A x
  without : ∀ A, ¬A z.val → ∀ x, A x → P x ∧ p A x = q A x
  absent : ¬P z.val ∨ (up q ∧ q U z.val < k)

def before (P : SetOf V) (q n : Score V) (k r : Nat) : Family V :=
  fun S => sub S P ∧ meets q n k r S

variable {P : SetOf V} {q : Score V} {z : Subtype U}
theorem edit (e : Edit U p n k r z P q) :
    before P q n k r S ↔ meets p n k r S ∧ ¬S z.val := by
  constructor
  · rintro ⟨s,h⟩
    have m : meets p n k r S :=
      fun x t => ⟨Nat.le_trans (h x t).1 (e.weaker S x),(h x t).2⟩
    refine ⟨m,fun t => ?_⟩
    rcases e.absent with a|⟨g,b⟩
    · exact a (s _ t)
    · exact Nat.not_le.mpr b (Nat.le_trans (h _ t).1
        (g _ _ (strip e.increasing e.negative e.dead m) _))
  · rintro ⟨h,s⟩
    refine ⟨fun x t => (e.without _ s x t).1,fun x t => ?_⟩
    rw [←(e.without _ s x t).2]
    exact h x t

theorem changes (e : Edit U p n k r z P q) (A : SetOf (Subtype U)) :
    (maximal (meets p n k r) (lift A) ↔
      maximal (meets (score U p) (score U n) k r) A) ∧
    (maximal (before P q n k r) (lift A) ↔
      maximal (old (meets (score U p) (score U n) k r) (fun x => x = z)) A) := by
  have s := fun T (m : meets p n k r T) => strip e.increasing e.negative e.dead m
  refine ⟨transport s (restrict U) A,
    transport (fun T b => s T ((edit e).mp b).1) ?_ A⟩
  intro B
  rw [edit e,restrict]
  unfold old
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨h,u⟩ x rfl
    exact u
  · exact fun t => ⟨z.property,t z rfl⟩
end SignedSeal
