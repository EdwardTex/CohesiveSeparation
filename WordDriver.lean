import WordSpace

namespace WordRAM
open Online
variable {w d u q : Nat} {M : Matrix d} {l : Layout M w} {mode : Interface}
  {p : Code w} {base : Heap w}

/- The online driver has the banks, dimension, interface selector and clock.
   No graph or matrix lookup is needed beyond the preloaded words. -/
def scan (m : Banks w) (mode : Interface) (x : InputBits d) : Tape w :=
  (List.range (slots d+1)).map (fun i =>
    if enabled x i then some (commandAt m i) else none) ++
  match mode with
  | .membership => [some (commandAt m (slots d+1))]
  | .changed => []

def driver (m : Banks w) (mode : Interface) (f : Nat) (xs : List (InputBits d)) :=
  serve (program m) (original m) f (scan m mode) 0 (work m) xs

theorem scans {m : Banks w} (e : ∀ i, i < 2^w → commandAt m i = l.command i)
    (b : slots d+1 < 2^w) (x : InputBits d) :
    scan m mode x = l.issue mode x := by
  unfold scan Layout.issue Layout.batch
  congr 1
  · apply List.map_congr_left
    intro i h
    have a := List.mem_range.mp h
    rw [e _ (Nat.lt_trans a b)]
    simp [Layout.command,Layout.request,Nat.le_of_lt_succ a]
  · cases mode <;> simp [e _ b,Layout.command,Nat.not_succ_le_self]

theorem simulate (s : l.API mode p base u q)
    (room : Fits w (d+1) (budget d u q) (slots d+2))
    (initial : Banks w) (xs : List (InputBits d)) (n : xs.length ≤ d+1) :
    let z := install p base l initial
    let a := driver z.1 mode (fuel (budget d u q) (slots d+2)) xs
    z.2 = 12*2^w ∧ a.bits = xs.map (answer M) ∧
    time a ≤ charge xs.length (budget d u q) (slots d+2) ∧
    traffic a ≤ xs.length * (8*(budget d u q + (slots d+2) + 1)+1) := by
  obtain ⟨z,r,b,c,t⟩ := installed p base l initial room.opcode
  have k := room.clock
  unfold fuel at k
  have eq : scan (d:=d) (install p base l initial).1 mode = l.issue mode :=
    funext fun x => scans t (by omega) x
  dsimp only [driver]
  rw [r,b,c,eq]
  exact ⟨z,Layout.transfer s room xs n⟩

/- The speedup factor s is an integer, so no analytic library or
   asymptotic conventions enter this calculation. -/
theorem pairBound {n s C : Nat} (a : 1 ≤ n) (b : s ≤ n)
    (i : u*s ≤ C*n) (j : q*s ≤ C*n*n) :
    ((2*n+1)*u + q + (2*n+2) + 2)*s ≤ (4*C+6)*n*n := by
  have y : (2*n+1)*u*s ≤ 3*(C*n*n) := calc
    _ = (2*n+1)*(u*s) := Nat.mul_assoc _ _ _
    _ ≤ (3*n)*(C*n) := Nat.mul_le_mul (by omega) i
    _ = _ := by ac_rfl
  have z := Nat.mul_le_mul (show 2*n+2+2 ≤ 6*n by omega) b
  rw [Nat.add_assoc _ (2*n+2),Nat.add_mul,Nat.add_mul,Nat.add_mul (4*C) 6,
    Nat.add_mul (4*C*n),Nat.mul_assoc 4 C n,Nat.mul_assoc 4 (C*n) n]
  omega

theorem cubic {s C : Nat} (b : s ≤ d+1)
    (i : u*s ≤ C*(d+1)) (j : q*s ≤ C*(d+1)*(d+1)) :
    charge (d+1) (budget d u q) (slots d+2) * s ≤ (4*C+6)*(d+1)^3 := by
  unfold charge budget slots
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (pairBound (Nat.succ_pos d) b i j))
  exact Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl)

def need (d u q : Nat) :=
  max (6889*HostSize.square d) (fuel (budget d u q) (slots d+2))

def width (d u q : Nat) := Nat.log2 (need d u q)+1

theorem capacity (d u q : Nat) :
    let w := width d u q
    Fits w (d+1) (budget d u q) (slots d+2) ∧
    6889*HostSize.square d ≤ 2^w ∧ 2^w ≤ 2*need d u q := by
  have a : need d u q < 2^width d u q := Nat.lt_log2_self
  have pos : 0 < HostSize.square d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have large : 6889*HostSize.square d ≤ need d u q := Nat.le_max_left _ _
  have t : fuel (budget d u q) (slots d+2) ≤ need d u q := Nat.le_max_right _ _
  have h : 4 ≤ width d u q := by
    apply Classical.byContradiction; intro e
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show width d u q ≤ 4 by omega)
    omega
  refine ⟨⟨h,?_,Nat.lt_of_le_of_lt t a⟩,by omega,?_⟩
  · unfold fuel slots at t
    dsimp
    omega
  · dsimp only [width]
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem setup {s C : Nat} (pos : 1 ≤ s) (b : s ≤ d+1)
    (i : u*s ≤ C*(d+1)) (j : q*s ≤ C*(d+1)*(d+1)) :
    12*2^width d u q ≤ 24*max 6889 (4*C+6)*HostSize.square d := by
  have a := (capacity d u q).2.2
  have y := pairBound (Nat.succ_pos d) b i j
  have h : fuel (budget d u q) (slots d+2) ≤ (4*C+6)*HostSize.square d := by
    rw [HostSize.square,← Nat.mul_assoc]
    apply Nat.le_trans _ y
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ pos)
    simp [fuel,budget,slots]
  have z : need d u q ≤ max 6889 (4*C+6)*HostSize.square d := by
    unfold need
    exact Nat.max_le.mpr ⟨(Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
      (Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))⟩
  rw [Nat.mul_assoc 24]
  omega

/- Prefix consistency also holds without any correctness or cost promise. -/
theorem prefixBits {X : Type} (p : Code w) (base : Heap w) (f : Nat)
    (issue : X → Tape w) (q : Nat) (c : Cache w) (xs ys : List X) :
    (serve p base f issue q c (xs++ys)).bits.take xs.length =
      (serve p base f issue q c xs).bits := by
  induction xs generalizing q c with
  | nil => simp [serve]
  | cons x xs ih => simp only [List.cons_append,List.length_cons,serve,List.take_succ_cons,ih]

theorem reduction {s C : Nat} (solver : l.API mode p base u q)
    (room : Fits w (d+1) (budget d u q) (slots d+2))
    (b : s ≤ d+1) (i : u*s ≤ C*(d+1)) (j : q*s ≤ C*(d+1)*(d+1))
    (initial : Banks w) (xs : List (InputBits d)) (n : xs.length ≤ d+1) :
    let z := install p base l initial
    let a := driver z.1 mode (fuel (budget d u q) (slots d+2)) xs
    z.2 = 12*2^w ∧ a.bits = xs.map (answer M) ∧
    time a * s ≤ (4*C+6)*(d+1)^3 ∧ traffic a * s ≤ 8*((4*C+6)*(d+1)^3) := by
  obtain ⟨e,r,t,v⟩ := simulate solver room initial xs n
  have h := cubic b i j
  have z := Nat.mul_le_mul_right (budget d u q + (slots d+2) + 2) n
  have y := Nat.le_trans (Nat.mul_le_mul_right s z) h
  refine ⟨e,r,Nat.le_trans (Nat.mul_le_mul_right s t) y,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right s v)
  apply Nat.le_trans _ (Nat.mul_le_mul_left 8 y)
  rw [← Nat.mul_assoc 8, Nat.mul_left_comm 8 xs.length]
  exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ (by omega))

end WordRAM
