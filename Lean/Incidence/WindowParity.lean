import Std

namespace WindowParity

-- Coefficients indexed by the incidence vector of the monomial.
abbrev Poly := List Bool → Bool
def step (x : Bool) (a : Poly) : Poly :=
  fun tail => a (false::tail) ^^ (x && a (true::tail))
def eval (X : List Bool) (a : Poly) := (X.foldl (fun b x => step x b) a) []
def live (n : Nat) (a : Poly) := ∃ t, List.length t = n ∧ a t = true
def size (t : List Bool) := (t.filter id).length

structure Job where
  a : Poly
  w : Nat

def safe (D n : Nat) (j : Job) :=
  j.w = 0 ∨ (live n j.a ∧
    ∀ t, List.length t = n → j.a t = true → j.w * 2^(size t) ≤ 2^D)

variable {D n : Nat} {j : Job}
open Classical in
noncomputable def branch (n : Nat) (x : Bool) (j : Job) : Job :=
  ⟨step x j.a, if live n (step (!x) j.a) then
    (if live n (step x j.a) then j.w else 0) else 2*j.w⟩

theorem oneLive {a : Poly} (h : live (n+1) a) (x : Bool)
    (dead : ¬live n (step (!x) a)) : live n (step x a) := by
  obtain ⟨t,b,g⟩ := h
  cases t with
  | nil => simp at b
  | cons y t =>
    simp only [List.length_cons,Nat.succ.injEq] at b
    have k : step (!x) a t ≠ true := fun p => dead ⟨t,b,p⟩
    refine ⟨t,b,?_⟩
    cases y <;> cases x <;> simp [step] at g k ⊢ <;>
      cases l : a (false::t) <;> cases r : a (true::t) <;> simp_all

theorem split (h : safe D (n+1) j) (x : Bool) : safe D n (branch n x j) := by
  classical
  rcases h with z|⟨u,h⟩
  · exact .inl (by simp [branch,z])
  by_cases other : live n (step (!x) j.a)
  · by_cases own : live n (step x j.a)
    · refine .inr ⟨own,?_⟩
      intro t b g
      change step x j.a t = true at g
      have m : j.a (false::t) = true ∨ j.a (true::t) = true := by
        cases i : j.a (false::t) <;> cases k : j.a (true::t) <;> simp_all [step]
      simp only [branch,if_pos other,if_pos own]
      rcases m with i|k
      · simpa [size] using h _ (by simp [b]) i
      · have y := h _ (by simp [b]) k
        simp [size,Nat.pow_succ,← Nat.mul_assoc] at y
        unfold size
        omega
    · exact .inl (by simp [branch,other,own])
  · refine .inr ⟨oneLive u x other,?_⟩
    intro t b g
    change step x j.a t = true at g
    have k : step (!x) j.a t ≠ true := fun e => other ⟨t,b,e⟩
    have i : j.a (true::t) = true := by
      cases x <;> cases l : j.a (true::t) <;> simp_all [step]
    have y := h _ (by simp [b]) i
    simpa [branch,other,size,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using y

theorem mass (j : Job) (n : Nat) :
    (branch n false j).w + (branch n true j).w ≥ 2*j.w := by
  classical
  by_cases h : live n (step true j.a) <;> by_cases g : live n (step false j.a) <;>
    simp [branch,h,g] <;> omega

def weight (L : List Job) := (L.map Job.w).sum

theorem select (L : List Job) (n : Nat) :
    ∃ x, weight L ≤ weight (L.map (branch n x)) := by
  have t : weight (L.map (branch n false)) + weight (L.map (branch n true)) ≥
      2*weight L := by
    induction L with
    | nil => simp [weight]
    | cons j L ih =>
      have z := mass j n
      simp only [List.map_cons,weight,List.sum_cons] at ih ⊢
      omega
  by_cases k : weight L ≤ weight (L.map (branch n false))
  · exact ⟨false,k⟩
  · exact ⟨true,by omega⟩

theorem hit (L : List Job) (h : ∀ j ∈ L, safe D n j) :
    ∃ X : List Bool, X.length = n ∧
      weight L ≤ (L.filter (fun j => eval X j.a)).length * 2^D := by
  induction n generalizing L with
  | zero =>
    refine ⟨[],rfl,?_⟩
    induction L with
    | nil => simp [weight]
    | cons j L ih =>
      have u := ih (fun a m => h a (List.mem_cons_of_mem _ m))
      have f : j.w ≤ (if eval [] j.a then 2^D else 0) := by
        rcases h j (by simp) with z|⟨⟨t,b,g⟩,p⟩
        · simp [z]
        have e := List.length_eq_zero_iff.mp b
        subst t
        simpa [size,eval,g] using p [] rfl g
      simp only [weight,List.map_cons,List.sum_cons,List.filter_cons] at u ⊢
      split <;> simp_all only [List.length_cons,Nat.add_mul,Nat.one_mul] <;>
        split at f <;> simp_all <;> omega
  | succ n ih =>
    obtain ⟨x,m⟩ := select L n
    have z : ∀ j ∈ L.map (branch n x), safe D n j := by
      intro a u
      obtain ⟨j,i,rfl⟩ := List.mem_map.mp u
      exact split (h j i) x
    obtain ⟨X,b,a⟩ := ih _ z
    refine ⟨x::X,by simp [b],?_⟩
    rw [List.filter_map,List.length_map] at a
    exact Nat.le_trans m a

end WindowParity
