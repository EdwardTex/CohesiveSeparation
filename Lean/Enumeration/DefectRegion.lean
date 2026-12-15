import RankJoin

/- A reusable criterion for the extension arcs. One interval per possible
   local neighborhood suffices for both local generation and net changes. -/
namespace DefectRegion
open DeltaFamily PrefixEnum LinkWalk
variable {V : Type} {S T C E Y : SetOf V} {P : Family V} {x : V}

def safe (P : Family V) (x : V) (E Y : SetOf V) :=
  ∀ A, P A → sub E A → sub A Y → P (put A x)

theorem localForm (h : hereditary P) (s : P S) (m : localNode P S x T)
    (g : safe P x E Y) (a : sub E (drop T x))
    (b : sub (drop T x) Y) :
    T = put (meet S Y) x := by
  have u : sub (drop T x) (meet S Y) :=
    fun z i => ⟨(m.1.2 _ i.1).resolve_right i.2,b z i⟩
  have i : sub T (put (meet S Y) x) := by
    intro z p
    by_cases k : z = x
    · exact .inr k
    exact .inl (u _ ⟨p,k⟩)
  have f := g _ (h _ _ (fun _ p => p.1) s) (comp a u) (fun _ p => p.2)
  exact antisym i (m.2 _ ⟨f,fun _ p => p.imp_left And.left⟩ i)

theorem region {Q : Family V} (g : safe Q x E Y)
    (a : sub E S) (b : ¬P (put S x)) :
    NetRoute.region P Q x S Y :=
  ⟨b,fun _ u v p => g _ p (comp a u) v⟩

variable (bad : V → V → Prop) (rule : V → Family V)
def neighbors (S : SetOf V) (x : V) : SetOf V := fun y => S y ∧ bad x y
def legal (S : SetOf V) := ∀ v, S v → rule v (neighbors bad S v)
def boundary (C : SetOf V) (x : V) := put (neighbors bad C x) x
def core (C : SetOf V) (x : V) : SetOf V :=
  fun z => C z ∧ ∃ y, boundary bad C x y ∧ bad y z
def domain (C : SetOf V) (x : V) : SetOf V :=
  fun z => z ≠ x ∧ ∀ y, boundary bad C x y → bad y z → C z

variable {bad rule}
theorem her (g : ∀ v, hereditary (rule v)) : hereditary (legal bad rule) :=
  fun _ _ s p v a => g v _ _ (fun y t => ⟨s y t.1,t.2⟩) (p v (s v a))

theorem cover (bad : V → V → Prop) (n : ¬C x) :
    sub (core bad C x) C ∧ sub C (domain bad C x) :=
  ⟨fun _ p => p.1,fun _ p => ⟨fun e => n (e ▸ p),fun _ _ _ => p⟩⟩

theorem compact (bad : V → V → Prop) (n : ¬C x) :
    sub C (domain bad (core bad C x) x) := by
  intro z a
  refine ⟨fun e => n (e ▸ a),fun y b t => ⟨a,y,?_,t⟩⟩
  exact b.imp_left fun k => ⟨k.1.1,k.2⟩

theorem decode (sym : ∀ x y, bad x y → bad y x)
    (g : ∀ v, hereditary (rule v)) (t : legal bad rule (put C x)) :
    safe (legal bad rule) x E (domain bad C x) := by
  intro A p _ y v i
  by_cases a : boundary bad C x v
  · have l : put C x v := a.imp_left And.left
    apply g v _ _ _ (t v l)
    rintro z ⟨j,b⟩
    exact ⟨j.imp_left (fun u => (y z u).2 v a b),b⟩
  have e := i.resolve_right (fun b => a (.inr b))
  apply g v _ _ _ (p v e)
  rintro z ⟨j,b⟩
  refine ⟨j.resolve_right ?_,b⟩
  rintro rfl
  have q := sym _ _ b
  exact a (.inl ⟨(y v e).2 _ (.inr rfl) q,q⟩)

theorem templates (sym : ∀ x y, bad x y → bad y x)
    (g : ∀ v, hereditary (rule v)) (t : legal bad rule (put C x)) (n : ¬C x) :
    sub C (domain bad (core bad C x) x) ∧
    safe (legal bad rule) x E (domain bad (core bad C x) x) :=
  ⟨compact bad n,decode sym g (her g _ _ (fun _ p => p.imp_left And.left) t)⟩
end DefectRegion
