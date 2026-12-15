import BiStreamIndex

namespace BiStream
open Cone BlockTools BiLoss DeltaFamily
variable {R C : Type} {f : Clock R C} {t now : Nat}
  {moves : Nat → R × C} {x i : R}

def chron (f : Clock R C) (moves : Nat → R × C) (now : Nat) :=
  ∀ n, n < now → ∀ r j, f r j = n+1 ↔ (r,j) = moves n

def atTime (f : Clock R C) (n : Nat) (r : R) (j : C) := f r j ≤ n
def piece (f : Clock R C) (l n : Nat) (r : R) := edited f r l n
def prefixHits (f : Clock R C) (t l h n : Nat) (x i : R) :=
  hits (atTime f n) (fun c => piece f l n x c ∧ ¬dirty f t h c) i

def trigger (f : Clock R C) (t l h n : Nat) (r i x : R) (y : C) :=
  ¬dirty f t h y ∧ ((r = x ∧ atTime f n i y) ∨ (i = x ∧ piece f l n r y))

theorem advance (ok : chron f moves now) (ne : x ≠ i) {l h n : Nat}
    (a : l ≤ n) (b : n < now) (j : C) :
    prefixHits f t l h (n+1) x i j ↔ prefixHits f t l h n x i j ∨
      (j = (moves n).2 ∧ trigger f t l h n x i (moves n).1 (moves n).2) := by
  have m := ok n b
  have eq (r : R) (c : C) :
      f r c = n+1 ↔ r = (moves n).1 ∧ c = (moves n).2 := by
    rw [m]
    exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩
  have g : atTime f (n+1) = add (atTime f n) (moves n).1 (moves n).2 := by
    funext r c; apply propext
    simp only [add,atTime,←eq]
    omega
  have d : piece f l (n+1) = add (piece f l n) (moves n).1 (moves n).2 := by
    funext r c; apply propext
    simp only [add,piece,edited,←eq]
    omega
  have missing : ¬atTime f n (moves n).1 (moves n).2 := by
    have := (eq _ _).mpr ⟨rfl,rfl⟩
    unfold atTime
    omega
  unfold prefixHits trigger
  rw [g,d]
  exact replayStep (D:=piece f l n) _ missing (fun _ _ e => e.2) _ _ ne _

open scoped Classical
noncomputable def takeHit (W : SetOf C) (event : Prop) (j : C) : SetOf C :=
  if event ∧ ¬Many 3 W then put W j else W

theorem record {S W : SetOf C} {event : Prop} {j : C} (v : sample S W) :
    sample (fun c => S c ∨ c = j ∧ event) (takeHit W event j) := by
  by_cases e : event
  · simp only [takeHit,e,and_true,true_and]
    by_cases b : Many 3 W
    · rw [if_neg (fun n => n b)]
      exact full v j b
    · rw [if_pos b]
      exact remember v j b
  · simpa [takeHit,e]

/- The keep/discard choice for a column is fixed at segment end h.
   We only need to evaluate the recurrence for active/tracked pairs. -/
noncomputable def replay (f : Clock R C) (moves : Nat → R × C)
    (t l h : Nat) (x i : R) : Nat → SetOf C
  | 0 => fun _ => False
  | n+1 =>
    let k := l+n
    takeHit (replay f moves t l h x i n)
      (trigger f t l h k x i (moves k).1 (moves k).2) (moves k).2

theorem replayCorrect (ok : chron f moves now) (ne : x ≠ i) {l h n : Nat}
    (b : l+n ≤ now) :
    sample (prefixHits f t l h (l+n) x i) (replay f moves t l h x i n) := by
  induction n with
  | zero =>
    exact ⟨fun _ h => h.elim,.inr (fun _ e => (Nat.not_lt_of_le e.1.1.2 e.1.1.1))⟩
  | succ n ih =>
    have eq := funext fun j => propext (advance (t:=t) (h:=h) ok ne
      (Nat.le_add_right l n) (show l+n < now by omega) j)
    rw [Nat.add_succ,eq,replay]
    exact record (ih (by omega))

noncomputable def summaries (f : Clock R C) (moves : Nat → R × C) (t : Nat) : Tables R C :=
  fun l h x i => replay f moves t l h x i (h-l)

theorem validReplay (ok : chron f moves now) (p : Partition now) :
    valid f t p (summaries f moves t) := by
  intro l h part x i ne _ _
  by_cases lh : l ≤ h
  · have e := replayCorrect (l:=l) (h:=h) (n:=h-l) (t:=t) ok ne
      (show l+(h-l) ≤ now from by rw [Nat.add_sub_of_le lh]; exact p.prior _ _ part)
    rw [Nat.add_sub_of_le lh] at e
    have eq : prefixHits f t l h h x i = localSet f t l h x i := by
      funext j
      simp only [prefixHits,hits,localSet,piece,atTime,and_assoc]
    rw [eq] at e
    exact e
  · unfold summaries
    rw [Nat.sub_eq_zero_of_le (by omega : h ≤ l),replay]
    exact ⟨fun _ e => e.elim,.inr (fun _ e => lh (Nat.le_trans (Nat.le_of_lt e.1.1) e.1.2))⟩

theorem lookup (ok : chron f moves now) (p : Partition now) (ne : x ≠ i)
    {k : Nat} (b : k ≤ 3) :
    Many k (answer f t p (summaries f moves t) x i) ↔ Many k (common (atTime f now) x i) :=
  capped (validReplay ok p) ne b

end BiStream
