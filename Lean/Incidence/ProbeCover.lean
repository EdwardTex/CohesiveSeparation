import CauseTable

namespace ProbeCover
open CauseTable

variable {I R : Type} {f : List I → R → Prop} {q : List I → Prop}
  {base : List I} {A B : R → Prop}

def hits (f : List I → R → Prop) (A : R → Prop) (X : List I) :=
  ∃ r, A r ∧ f X r
def nonzero (f : List I → R → Prop) (X : List I) := ∃ r, f X r
def covers (base : List I) (f : List I → R → Prop) (q : List I → Prop) (A : R → Prop) :=
  ∀ X, X ⊆ base → q X → hits f A X

theorem reduce (mono : ∀ r, Pos (fun X => f X r)) :
    covers base f q A ↔
    ∀ Y, Y ⊆ base → Minimal q Y → hits f A Y := by
  constructor
  · exact fun p Y b h => p _ b h.1
  intro p X b h
  obtain ⟨Y,i,m⟩ := least h
  obtain ⟨r,t,w⟩ := p Y (fun _ u => b (i u)) m
  exact ⟨r,t,mono r i w⟩

def active (f : List I → R → Prop) (test : R → List I) (r : R) :=
  nonzero f (test r)

-- The complete class of each color suffices to decide whether it is forced.
theorem uniqueBasis (mono : ∀ r, Pos (fun X => f X r))
    (empty : ¬nonzero f []) (col : I → R)
    (pin : ∀ Y, Y ⊆ base → Minimal (nonzero f) Y →
      ∀ r, f Y r → ∀ i ∈ Y, col i = r)
    (test : R → List I) (h : ∀ r i, i ∈ test r ↔ i ∈ base ∧ col i = r) :
    covers base f (nonzero f) A ↔ ∀ r, active f test r → A r := by
  rw [reduce mono]
  constructor
  · intro p r m
    obtain ⟨Y,i,z⟩ := least (F := nonzero f) m
    have b : Y ⊆ base := fun x u => ((h r x).mp (i u)).1
    obtain ⟨a,t,j⟩ := p _ b z
    cases Y with
    | nil => exact (empty z.1).elim
    | cons x xs =>
      have v := pin _ b z a j x (by simp)
      have w := ((h r x).mp (i (by simp))).2
      exact (v.symm.trans w) ▸ t
  · intro p Y b m
    obtain ⟨r,t⟩ := m.1
    have i : Y ⊆ test r := fun x u => (h r x).mpr ⟨b u,pin Y b m r t x u⟩
    exact ⟨r,p r ⟨r,mono r i t⟩,t⟩

-- A value-preserving column map also transfers coverage of an external target.
theorem transfer {S : Type} {g : List I → S → Prop} (u : R → S)
    (eq : ∀ X r, f X r ↔ g X (u r)) (sel : S → Prop)
    (exactImage : ∀ s, sel s ↔ ∃ r, A r ∧ u r = s) :
    covers base f q A ↔ covers base g q sel := by
  constructor
  · intro h X b e
    obtain ⟨r,t,l⟩ := h X b e
    exact ⟨u r,(exactImage _).mpr ⟨r,t,rfl⟩,(eq X r).mp l⟩
  · intro h X b e
    obtain ⟨s,t,l⟩ := h X b e
    obtain ⟨r,j,rfl⟩ := (exactImage s).mp t
    exact ⟨r,j,(eq X r).mpr l⟩

inductive Tree (R : Type) where
  | say (v : Bool)
  | ask (r : R) (no yes : Tree R)

def path : Tree R → List R
  | .say _ => []
  | .ask r no _ => r :: path no

def run (reads : R → Bool) : Tree R → Bool
  | .say v => v
  | .ask r no yes => if reads r then run reads yes else run reads no

theorem silent (t : Tree R) (reads : R → Bool) (no : ∀ r ∈ path t, reads r = false) :
    run reads t = run (fun _ => false) t := by
  induction t with
  | say => rfl
  | ask r a b ih _ =>
    simp only [run,no r (by simp [path]),Bool.false_eq_true,↓reduceIte]
    exact ih (fun x m => no x (by simp [path,m]))

theorem adaptive (t : Tree R) (reads : List I → R → Bool)
    (empty : ∀ r, reads [] r = false)
    (solves : ∀ X, X ⊆ base → (run (reads X) t = true ↔ nonzero f X))
    (matchRows : ∀ X r, f X r ↔ reads X r = true) :
    covers base f (nonzero f) (fun r => r ∈ path t) := by
  intro X b p
  apply Classical.byContradiction
  intro n
  have off : ∀ r ∈ path t, reads X r = false := by
    intro r m
    cases v : reads X r with
    | false => rfl
    | true => exact (n ⟨r,m,(matchRows X r).mpr v⟩).elim
  have y := (solves X b).mpr p
  rw [silent t _ off,← silent t (reads []) (fun r _ => empty r)] at y
  obtain ⟨r,h⟩ := (solves [] (by simp)).mp y
  simpa [empty] using (matchRows [] r).mp h

end ProbeCover
