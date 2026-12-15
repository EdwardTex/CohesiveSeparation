import WordSchedule

/- Per-operation correctness, an amortized bound on quiet histories,
   and a fixed table. No hypothesis about the answer of a whole run. -/
namespace WordRAM
open Online
variable {d w : Nat} {M : Matrix d} {p : Code w} {base : Heap w}

abbrev Slot (d : Nat) := Fin (slots d+1)
abbrev Address (w : Nat) := W w × W w

def insert (a : Address w) : Call w := ⟨false,a.1,a.2⟩
def probe (a : Address w) : Call w := ⟨true,a.1,a.2⟩
def budget (d u q : Nat) := (slots d+1)*u + q

structure Layout (M : Matrix d) (w : Nat) where
  Graph : Type
  initial : Graph
  image : InputBits d → Nat → Graph
  edge : Slot d → Address w
  mark : Address w
  legal : Graph → Graph → Address w → Prop
  same : Graph → Graph → Prop
  value : Graph → Prop
  start : ∀ x, image x 0 = initial
  skip : ∀ x (j : Slot d), enabled x j.val = false → image x j.val = image x (j.val+1)
  add : ∀ x (j : Slot d), enabled x j.val = true →
    legal (image x j.val) (image x (j.val+1)) (edge j)
  quiet : ∀ x, ¬hit M x → ∀ j, j ≤ slots d → same (image x j) (image x (j+1))
  flag : ∀ x, ¬same (image x (slots d)) (image x (slots d+1)) ↔ hit M x
  read : ∀ x, value (image x (slots d+1)) ↔ hit M x

namespace Layout
variable (l : Layout M w)

def request (x : InputBits d) (i : Nat) : Option (Call w) :=
  if h : i ≤ slots d then
    if enabled x i then some (insert (l.edge ⟨i,Nat.lt_succ_of_le h⟩)) else none
  else none

def batch (x : InputBits d) (n : Nat) := (List.range n).map (l.request x)
def issue (mode : Interface) (x : InputBits d) :=
  l.batch x (slots d+1) ++
    match mode with
    | .membership => [some (probe l.mark)]
    | .changed => []

theorem length (mode : Interface) (x : InputBits d) :
    (l.issue mode x).length ≤ slots d+2 := by
  cases mode <;> simp [issue,batch] <;> omega

def quietPath (x : InputBits d) := ∀ i, i ≤ slots d → l.same (l.image x i) (l.image x (i+1))

/- A disabled slot is free to the solver. Charge an actual update
   or the optional final query only. -/
def bill (u q : Nat) : Tape w → Nat
  | [] => 0
  | none::xs => bill u q xs
  | some c::xs => (if c.query then q else u) + bill u q xs

theorem billAppend (u q : Nat) (xs ys : Tape w) :
    bill u q (xs++ys) = bill u q xs + bill u q ys := by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih => cases a <;> simp [bill,ih,Nat.add_assoc]

theorem amount (mode : Interface) (x : InputBits d) (u q : Nat) :
    bill u q (l.issue mode x) ≤ budget d u q := by
  have b (n : Nat) : bill u q (l.batch x n) ≤ n*u := by
    induction n with
    | zero => simp [batch,bill]
    | succ n ih =>
      rw [batch,List.range_succ,List.map_append,billAppend,Nat.succ_mul]
      apply Nat.add_le_add ih
      simp only [List.map_cons,List.map_nil,request]
      split
      · split <;> simp [bill,insert]
      · simp [bill]
  unfold issue budget
  rw [billAppend]
  apply Nat.add_le_add (b _)
  cases mode <;> simp [bill,probe]

/- The representation is an invariant of the current physical snapshot
   and persistent heap. It need not identify a canonical data structure. -/
structure API (mode : Interface) (p : Code w) (base : Heap w) (u q : Nat) where
  represents : l.Graph → Heap w → Prop
  start : represents l.initial base
  update : ∀ x (j : Slot d) h, enabled x j.val = true →
    let A := l.image x j.val
    let B := l.image x (j.val+1)
    let e := l.edge j
    l.legal A B e → represents A h →
    ∃ n h' z, Returns p h (boot (insert e)) n h' z ∧ represents B h' ∧
      (mode = .changed → (z = true ↔ ¬ l.same A B))
  query : mode = .membership → ∀ x h,
    let A := l.image x (slots d+1)
    represents A h →
    ∃ n h' z, Returns p h (boot (probe l.mark)) n h' z ∧ (z = true ↔ l.value A)
  amortized : ∀ x, l.quietPath x → ∀ n h' z,
    Session p base false (l.issue mode x) n h' z → n ≤ bill u q (l.issue mode x)

variable {mode : Interface} {u q : Nat} {l : Layout M w}

theorem join {xs ys : Tape w} {h t r : Heap w} {a b z : Bool} {m n : Nat}
    (s : Session p h a xs m t b) (d : Session p t b ys n r z) :
    Session p h a (xs++ys) (m+n) r z := by
  induction s with
  | nil => simpa using d
  | skip _ ih => exact .skip (ih d)
  | call f _ ih => rw [Nat.add_assoc]; exact .call f (ih d)

theorem append {xs : Tape w} {h t r : Heap w} {a b z : Bool} {m n : Nat} {c : Call w}
    (s : Session p h a xs m t b) (d : Returns p t (boot c) n r z) :
    Session p h a (xs++[some c]) (m+n) r z :=
  join s (.call d .nil)

theorem initialSegment (s : l.API mode p base u q) (x : InputBits d)
    (i : Nat) (t : i ≤ slots d) :
    ∃ m h z, Session p base false (l.batch x i) m h z ∧ s.represents (l.image x i) h := by
  induction i with
  | zero => exact ⟨0,base,false,.nil,by rw [l.start]; exact s.start⟩
  | succ i ih =>
    obtain ⟨m,h,z,r,a⟩ := ih (by omega)
    have b : i ≤ slots d := by omega
    rw [batch,List.range_succ,List.map_append,List.map_cons,List.map_nil,request,dif_pos b]
    cases e : enabled x i with
    | false =>
      rw [if_neg (by decide)]
      exact ⟨m,h,z,join r (.skip .nil),by rw [←l.skip x ⟨i,Nat.lt_succ_of_le b⟩ e]; exact a⟩
    | true =>
      obtain ⟨n,h',y,v,g,_⟩ := s.update x ⟨i,Nat.lt_succ_of_le b⟩ h e (l.add _ _ e) a
      exact ⟨m+n,h',y,append r v,g⟩

theorem complete (s : l.API mode p base u q) (x : InputBits d) :
    ∃ n h, Session p base false (l.issue mode x) n h (answer M x) := by
  obtain ⟨m,h,z,r,a⟩ := initialSegment s x (slots d) (Nat.le_refl _)
  obtain ⟨n,h',b,f,g,c⟩ := s.update x ⟨slots d,Nat.lt_succ_self _⟩ h (backBit x) (l.add _ _ (backBit x)) a
  have y : Session p base false (l.batch x (slots d+1)) (m+n) h' b := by
    rw [batch,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      request,dif_pos (Nat.le_refl _),if_pos (backBit x)]
    exact append r f
  cases mode with
  | changed =>
    have eq : b = answer M x := Bool.eq_iff_iff.mpr
      ((c rfl).trans ((l.flag x).trans (target M x).symm))
    exact ⟨_,_,by simpa [issue,eq] using y⟩
  | membership =>
    obtain ⟨k,r',b',a',c'⟩ := s.query rfl x _ g
    have eq : b' = answer M x := Bool.eq_iff_iff.mpr
      (c'.trans ((l.read x).trans (target M x).symm))
    rw [← eq]
    exact ⟨_,_,append y a'⟩

theorem contract (s : l.API mode p base u q) :
    Contract p base (l.issue mode) (answer M) (budget d u q) (slots d+2) := by
  refine ⟨l.length mode,fun x => ?_⟩
  obtain ⟨n,h,r⟩ := complete s x
  refine ⟨n,h,r,fun e => Nat.le_trans (s.amortized x (l.quiet x ?_) _ _ _ r) (l.amount _ _ _ _)⟩
  exact fun yes => Bool.false_ne_true (e.symm.trans ((target M x).mpr yes))

theorem transfer (s : l.API mode p base u q)
    (room : Fits w (d+1) (budget d u q) (slots d+2))
    (xs : List (InputBits d)) (n : xs.length ≤ d+1) :
    let a := serve p base (fuel (budget d u q) (slots d+2)) (l.issue mode) 0 (empty w) xs
    a.bits = xs.map (answer M) ∧
    time a ≤ xs.length * (budget d u q + (slots d+2) + 2) ∧
    traffic a ≤ xs.length * (8*(budget d u q + (slots d+2) + 1)+1) :=
  online (contract s) xs (Nat.lt_of_le_of_lt n room.generations)

end Layout
end WordRAM
