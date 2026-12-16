import Std

/- Greedy extraction of a static snapshot from an amortized update bound.
   The state includes the record of previously consumed queries. -/
namespace ProbeSnapshot
variable {State Query : Type}

structure Machine (State Query : Type) where
  ready : State → Query → Prop
  next : State → Query → State
  cost : State → Query → Nat

variable (M : Machine State Query)

inductive Trace (s : State) : Nat → State → Nat → Prop where
  | start : Trace s 0 s 0
  | step {i t w} (p : Trace s i t w) (q : Query) (ok : M.ready t q) :
      Trace s (i+1) (M.next t q) (w + M.cost t q)

def cheap (s : State) (B : Nat) := ∀ q, M.ready s q → M.cost s q ≤ B

variable {s t : State} {B n i w : Nat}

theorem expensive
    (no : ∀ j u a, Trace M s j u a → j < n → ¬cheap M u B)
    (le : i ≤ n) : ∃ u a, Trace M s i u a ∧ i*(B+1) ≤ a := by
  induction i with
  | zero => exact ⟨s,0,.start,by simp⟩
  | succ j ih =>
    obtain ⟨u,a,h,l⟩ := ih (by omega)
    have bad : ∃ q, M.ready u q ∧ B < M.cost u q := by
      apply Classical.byContradiction
      intro e
      exact no j u a h le (fun q r => Nat.le_of_not_gt (fun c => e ⟨q,r,c⟩))
    obtain ⟨q,r,c⟩ := bad
    exact ⟨_,_,.step h q r,by rw [Nat.succ_mul]; omega⟩

-- n includes enough queries to pay for the preceding marking phase.
theorem snapshot (pos : 0 < n)
    (bound : ∀ j u a, Trace M s j u a → j ≤ n → a ≤ n*B) :
    ∃ j u a, Trace M s j u a ∧ j < n ∧ a ≤ n*B ∧ cheap M u B := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨u,a,h,l⟩ := expensive M (s:=s) (B:=B) (n:=n)
    (fun j u a h b t => fail ⟨j,u,a,h,b,bound _ _ _ h (Nat.le_of_lt b),t⟩) (Nat.le_refl n)
  have := bound _ _ _ h (Nat.le_refl _)
  rw [Nat.mul_succ] at l
  omega

-- No memory depending only on the public host must be stored per key set.
abbrev Memory := Nat → Nat
def write (m : Memory) (e : Nat × Nat) : Memory :=
  fun i => if i = e.1 then e.2 else m i

def patch (m : Memory) : List (Nat × Nat) → Memory
  | [] => m
  | e::L => write (patch m L) e

theorem untouched (m : Memory) (L : List (Nat × Nat)) (i : Nat)
    (n : i ∉ L.map Prod.fst) : patch m L i = m i := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map,List.mem_cons,not_or] at n
    simp [patch,write,n.1,ih n.2]

theorem recover (m : Memory) (L : List (Nat × Nat)) (i : Nat) :
    patch m L i = if i ∈ L.map Prod.fst then patch (fun _ => 0) L i else m i := by
  induction L with
  | nil => simp [patch]
  | cons e L ih =>
    by_cases h : i = e.1
    · simp [patch,write,h]
    simp [patch,write,h,ih,List.mem_cons]
    by_cases t : i ∈ L.map Prod.fst
    · rw [if_pos t, if_pos (List.mem_cons.mpr (Or.inr t))]
    · rw [if_neg t, if_neg (fun u => t ((List.mem_cons.mp u).resolve_left h))]

theorem birthTest (q : Nat) (hit : Bool) :
    q < (if hit then q+1 else min q 2) ↔ hit = true := by cases hit <;> simp <;> omega

-- A column is a path, represented by the predicate on its edges.
-- A selected edge is absent from the input subgraph.
def hit {E : Type} (missing path : E → Prop) := ∃ e, missing e ∧ path e

theorem intact {E : Type} (missing path : E → Prop) :
    (¬hit missing path) ↔ ∀ e, path e → ¬missing e :=
  ⟨fun h e p m => h ⟨e,m,p⟩, fun h ⟨e,m,p⟩ => h e p m⟩

-- For a cumulative output the previous negative answers can be discarded.
theorem nextColumn {E : Type} {missing prior column : E → Prop}
    (h : ¬hit missing prior) :
    hit missing (fun e => prior e ∨ column e) ↔ hit missing column := by
  constructor
  · rintro ⟨e,m,p|c⟩
    · exact (h ⟨e,m,p⟩).elim
    · exact ⟨e,m,c⟩
  · rintro ⟨e,m,c⟩
    exact ⟨e,m,.inr c⟩

-- Only negative continuations are charged. A positive continuation is
-- answered either by its output or by timing out at the snapshot budget.
theorem timeout (pos : 0 < n)
    (bound : ∀ j u a, Trace M s j u a → j ≤ n → a ≤ n*B)
    (valid : State → Query → Prop) (yes : Query → Prop)
    (answer : State → Query → Prop)
    (neg : ∀ j u a, Trace M s j u a → ∀ q, valid u q → ¬yes q → M.ready u q)
    (correct : ∀ j u a, Trace M s j u a → ∀ q, valid u q →
      M.cost u q ≤ B → (answer u q ↔ yes q)) :
    ∃ j u a, Trace M s j u a ∧ j < n ∧ a ≤ n*B ∧
      ∀ q, valid u q → ((B < M.cost u q ∨ (M.cost u q ≤ B ∧ answer u q)) ↔ yes q) := by
  obtain ⟨j,u,a,t,l,b,c⟩ := snapshot M pos bound
  refine ⟨j,u,a,t,l,b,fun q v => ?_⟩
  by_cases small : M.cost u q ≤ B
  · simp [small, Nat.not_lt.mpr small, correct j u a t q v small]
  · have y : yes q := Classical.byContradiction (fun z => small (c q (neg j u a t q v z)))
    exact ⟨fun _ => y, fun _ => .inl (Nat.lt_of_not_ge small)⟩

end ProbeSnapshot
