import Std

/- Relax one forbidden set E. Objects and ground sets are predicates,
   so the same statement covers edges, biclique cells and hyperedges. -/
namespace DeltaFamily
abbrev SetOf (V : Type) := V → Prop
abbrev Family (V : Type) := SetOf V → Prop
variable {V : Type} {P : Family V} {E U T S : SetOf V} {x : V}

def sub (A B : SetOf V) := ∀ x, A x → B x
def drop (A : SetOf V) (x : V) : SetOf V := fun y => A y ∧ y ≠ x
def put (A : SetOf V) (x : V) : SetOf V := fun y => A y ∨ y = x
def union (A B : SetOf V) : SetOf V := fun y => A y ∨ B y
def hereditary (P : Family V) := ∀ A B, sub A B → P B → P A
def maximal (P : Family V) (S : SetOf V) :=
  P S ∧ ∀ T, P T → sub S T → sub T S
def old (P : Family V) (E : SetOf V) : Family V := fun S => P S ∧ ¬sub E S
def birth (P : Family V) (E S : SetOf V) :=
  maximal P S ∧ ¬maximal (old P E) S
def loss (P : Family V) (E S : SetOf V) :=
  maximal (old P E) S ∧ ¬maximal P S

theorem reflSub (A : SetOf V) : sub A A := fun _ a => a
theorem comp {A B C : SetOf V} (h : sub A B) (g : sub B C) : sub A C :=
  fun _ a => g _ (h _ a)
theorem antisym (h : sub U T) (g : sub T U) : U = T :=
  funext fun z => propext ⟨h z,g z⟩

theorem birthIff : birth P E S ↔ maximal P S ∧ sub E S := by
  constructor
  · rintro ⟨h,n⟩
    exact ⟨h,Classical.byContradiction fun t =>
      n ⟨⟨h.1,t⟩,fun _ p => h.2 _ p.1⟩⟩
  · exact fun h => ⟨h.1,fun m => m.1.2 h.2⟩

theorem recover (b : birth P E T) (m : E x) :
    union (drop T x) E = T := by
  have t := (birthIff.mp b).2
  funext y
  apply propext
  constructor
  · exact fun p => p.elim And.left (t y)
  · intro q
    by_cases e : y = x
    · exact .inr (e.symm ▸ m)
    · exact .inl ⟨q,e⟩

/-- The old maximum under inclusion misses exactly one member of E.
    Every strict feasible extension is the same new maximal solution. -/
theorem extension (her : hereditary P) (l : loss P E U) :
    ∃ x, E x ∧ ¬U x ∧ birth P E (union U E) ∧ U = drop (union U E) x := by
  have ex : ∃ T, P T ∧ sub U T ∧ ¬sub T U := by
    apply Classical.byContradiction
    intro n
    exact l.2 ⟨l.1.1.1,fun A p t => Classical.byContradiction fun a => n ⟨A,p,t,a⟩⟩
  obtain ⟨A,p,t,n⟩ := ex
  have ea : sub E A := Classical.byContradiction fun h => n (l.1.2 _ ⟨p,h⟩ t)
  have miss : ∃ x, E x ∧ ¬U x := by
    apply Classical.byContradiction
    intro no
    exact l.1.1.2 fun z m => Classical.byContradiction fun u => no ⟨z,m,u⟩
  obtain ⟨x,m,d⟩ := miss
  have face : ∀ B, P B → sub U B → sub (drop B x) U := by
    intro B q s
    apply l.1.2
    · exact ⟨her _ B (fun _ a => a.1) q,fun w => (w x m).2 rfl⟩
    · exact fun y u => ⟨s y u,fun e => d (e ▸ u)⟩
  have good : P (union U E) := her _ _ (fun z a => a.elim (t z) (ea z)) p
  refine ⟨x,m,d,birthIff.mpr ⟨⟨good,?_⟩,fun _ a => .inr a⟩,?_⟩
  · intro B q s z a
    by_cases e : z = x
    · exact .inr (e.symm ▸ m)
    · exact .inl (face B q (fun _ u => s _ (.inl u)) z ⟨a,e⟩)
  · exact antisym (fun z u => ⟨.inl u,fun e => d (e ▸ u)⟩)
      (face _ good (fun _ a => .inl a))

theorem lossIff (her : hereditary P) :
    loss P E U ↔ maximal (old P E) U ∧ ∃ T x, birth P E T ∧ E x ∧ U = drop T x := by
  constructor
  · intro l
    obtain ⟨x,m,_,b,e⟩ := extension her l
    exact ⟨l.1,_,x,b,m,e⟩
  · rintro ⟨a,T,x,b,m,rfl⟩
    exact ⟨a,fun t => (t.2 T b.1.1 (fun _ h => h.1) x ((birthIff.mp b).2 x m)).2 rfl⟩

theorem unique {y : V} (a : birth P E S) (b : birth P E T)
    (m : E x) (n : E y) (e : drop S x = drop T y) : S = T ∧ x = y := by
  have h : S = T := (recover a m).symm.trans ((congrArg (fun W => union W E) e).trans (recover b n))
  refine ⟨h,Classical.byContradiction fun ne => ?_⟩
  have q : drop T y x := ⟨(birthIff.mp b).2 x m,ne⟩
  rw [← e] at q
  exact q.2 rfl

/-- Mandatory vertices are contracted away. -/
def residual (P : Family V) (E : SetOf V) : Family V :=
  fun S => (∀ x, S x → ¬E x) ∧ P (union S E)

theorem link (her : hereditary P) : hereditary (residual P E) := by
  intro A B s p
  exact ⟨fun x a => p.1 x (s _ a),her _ _ (fun y m => m.imp_left (s y)) p.2⟩

theorem liftIff (d : ∀ x, S x → ¬E x) :
    maximal (residual P E) S ↔ birth P E (union S E) := by
  rw [birthIff]
  constructor
  · rintro ⟨⟨_,p⟩,m⟩
    refine ⟨⟨p,?_⟩,fun _ a => .inr a⟩
    intro B q t x a
    by_cases e : E x
    · exact .inr e
    let R := fun y => B y ∧ ¬E y
    have eq : union R E = B := by
      apply antisym
      · exact fun y h => h.elim And.left (fun u => t _ (.inr u))
      · intro y h
        by_cases v : E y
        · exact .inr v
        · exact .inl ⟨h,v⟩
    exact .inl (m R ⟨fun _ h => h.2,eq.symm ▸ q⟩
      (fun y h => ⟨t y (.inl h),d y h⟩) x ⟨a,e⟩)
  · rintro ⟨⟨p,m⟩,_⟩
    refine ⟨⟨d,p⟩,fun T q s x a => ?_⟩
    exact (m _ q.2 (fun y h => h.imp_left (s y)) x (.inl a)).resolve_right (q.1 x a)

theorem project (b : birth P E S) :
    ∃ T, maximal (residual P E) T ∧ union T E = S := by
  let T := fun x => S x ∧ ¬E x
  have eq : union T E = S := by
    apply antisym
    · exact fun x a => a.elim And.left ((birthIff.mp b).2 x)
    · intro x a
      by_cases m : E x
      · exact .inr m
      · exact .inl ⟨a,m⟩
  exact ⟨T,(liftIff (fun _ h => h.2)).mpr (eq.symm ▸ b),eq⟩
end DeltaFamily
