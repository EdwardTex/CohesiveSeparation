import WordRAM

/- The preprocessed image is read-only. A pair gets an unused positive
   tag. A timed-out pair may leave arbitrary words in the two work banks. -/
namespace WordRAM
variable {w : Nat}

structure Cache (w : Nat) where
  stamp : Heap w
  data : Heap w

def clean (c : Cache w) (q : Nat) := ∀ a, (c.stamp a).toNat ≤ q

def empty (w : Nat) : Cache w := ⟨fun _ => 0,fun _ => 0⟩

def view (base : Heap w) (e : W w) (c : Cache w) : Heap w :=
  fun a => if c.stamp a = e then c.data a else base a

def save (e : W w) (c : Cache w) (a v : W w) : Cache w :=
  ⟨put c.stamp a e,put c.data a v⟩

def tagged (base : Heap w) (e : W w) : Bus w (Cache w) :=
  ⟨view base e,save e,2,2⟩

theorem coherent (base : Heap w) (e : W w) (c : Cache w) (a v : W w) :
    view base e (save e c a v) = put (view base e c) a v := by
  funext b
  by_cases eq : b = a <;> simp [save,put,view,eq]

theorem fresh {q : Nat} (base : Heap w) (e : W w) (c : Cache w)
    (t : e.toNat = q+1) (u : clean c q) : view base e c = base := by
  funext a
  have n : c.stamp a ≠ e := fun h => by have := u a; rw [h,t] at this; omega
  simp [view,n]

theorem update {q : Nat} (e : W w) (c : Cache w)
    (t : e.toNat ≤ q) (u : clean c q) (a v : W w) : clean (save e c a v) q := by
  intro b
  by_cases h : b = a
  · simpa [save,put,h]
  · simpa [save,put,h] using u b

theorem oneStep {q : Nat} (base : Heap w) (e : W w) (c : Cache w)
    (t : e.toNat ≤ q) (u : clean c q) (p : Code w) (s : CPU w) :
    let a := step (tagged base e) p c s
    let b := step (plain w) p (view base e c) s
    a.control = b.control ∧ view base e a.state = b.state ∧
      clean a.state q ∧ a.reads+a.writes ≤ 2 := by
  cases h : decode p s <;> simp [step,h,plain,tagged,coherent,u,update e c t u]

/- ROM and dispatch are counted even for instructions that access no
   simulated data. The simulator never mutates the base bank. -/
theorem replay {q : Nat} (base : Heap w) (e : W w) (c : Cache w)
    (t : e.toNat ≤ q) (u : clean c q) (p : Code w) (f : Nat)
    (m : Control w) (xs : Tape w) :
    let a := run (tagged base e) p f c m xs
    let b := run (plain w) p f (view base e c) m xs
    a.answer = b.answer ∧ view base e a.state = b.state ∧ clean a.state q ∧
    a.ticks = b.ticks ∧ a.ticks ≤ f ∧ a.reads+a.writes ≤ 8*a.ticks := by
  induction f generalizing c m xs with
  | zero => simp [run,u]
  | succ f ih =>
    cases m with
    | ready z =>
      cases xs with
      | nil => simp [run,u]
      | cons x xs =>
        cases x with
        | none =>
          obtain ⟨a,b,r,d,l,s⟩ := ih c u (.ready z) xs
          simp only [run,Result.pay]
          refine ⟨a,b,r,congrArg Nat.succ d,Nat.succ_le_succ l,?_⟩
          omega
        | some y =>
          obtain ⟨a,b,r,d,l,s⟩ := ih c u (.busy (boot y)) xs
          simp only [run,Result.pay]
          refine ⟨a,b,r,congrArg Nat.succ d,Nat.succ_le_succ l,?_⟩
          omega
    | busy s =>
      obtain ⟨a,b,r,z⟩ := oneStep base e c t u p s
      let j := step (tagged base e) p c s
      obtain ⟨g,v,y,d,l,i⟩ := ih j.state r j.control xs
      rw [run,run]
      simp only [Result.pay,← a,← b]
      refine ⟨g,v,y,congrArg Nat.succ d,Nat.succ_le_succ l,?_⟩
      dsimp [j] at i
      omega

def epoch (w q : Nat) := BitVec.ofNat w (q+1)

def once (p : Code w) (base : Heap w) (f q : Nat) (c : Cache w) (xs : Tape w) :=
  run (tagged base (epoch w q)) p f c (.ready false) xs

theorem bounded {p : Code w} {base finish : Heap w} {n f q : Nat}
    {xs : Tape w} {z : Bool} {c : Cache w}
    (h : Session p base false xs n finish z)
    (fast : z = false → n + xs.length + 1 ≤ f)
    (room : q+1 < 2^w) (u : clean c q) :
    let a := once p base f q c xs
    a.answer.getD true = z ∧ clean a.state (q+1) ∧
    a.ticks ≤ f ∧ a.reads+a.writes ≤ 8*f := by
  have r : (epoch w q).toNat = q+1 := by simp [epoch,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room]
  have b := replay base (epoch w q) c (Nat.le_of_eq r)
    (fun i => Nat.le_succ_of_le (u i)) p f (.ready false) xs
  dsimp only at b
  rw [fresh base _ c r u,exactTime h] at b
  obtain ⟨t,_,l,_,j,k⟩ := b
  refine ⟨?_,l,j,Nat.le_trans k (Nat.mul_le_mul_left _ j)⟩
  simp only [once,t]
  cases z
  · simp [fast rfl]
  · split <;> rfl
end WordRAM
