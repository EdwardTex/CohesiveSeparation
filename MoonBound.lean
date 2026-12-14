import FivePoint
namespace MoonBound
open Pivot FivePoint
open scoped Classical

def g : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n+5 => 3*g (n+2)

theorem plus (n : Nat) (h : 2 ≤ n) : g (n+3) = 3*g n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 2 k]; rfl

theorem gm (n : Nat) : g n ≤ g (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | k+5 => exact Nat.mul_le_mul_left 3 (ih (k+2) (by omega))

theorem up {m n : Nat} (h : m ≤ n) : g m ≤ g n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (by omega)) (gm _)

theorem two (n : Nat) : 2*g n ≤ g (n+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | k+5 =>
      change 2*(3*g (k+2)) ≤ 3*g (k+2+2)
      have := ih (k+2) (by omega); omega

theorem three (n : Nat) : 3*g n ≤ g (n+3) := by
  match n with
  | 0 | 1 => decide
  | k+2 => exact Nat.le_refl _

theorem mul (d n : Nat) : d*g n ≤ g (n+d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp
    | 1 => simpa using gm n
    | 2 => exact two n
    | 3 => exact three n
    | 4 => change 4*g n ≤ g (n+2+2); have := two n; have := two (n+2); omega
    | k+5 =>
      have a : k+5 ≤ 3*(k+2) := by omega
      have p := Nat.mul_le_mul_right (g n) a
      rw [Nat.mul_assoc] at p
      exact Nat.le_trans p (Nat.le_trans (Nat.mul_le_mul_left 3 (ih (k+2) (by omega))) (three _))

variable {V : Type}
theorem minimum (f : V → Nat) {D : List V} (ne : D ≠ []) :
    ∃ x ∈ D, ∀ y ∈ D, f x ≤ f y := by
  induction D with
  | nil => contradiction
  | cons a D ih =>
    by_cases h : D = []
    · subst D; exact ⟨a,by simp,by simp⟩
    obtain ⟨x,m,b⟩ := ih h
    by_cases k : f a ≤ f x
    · refine ⟨a,by simp,?_⟩
      intro y my
      rcases List.mem_cons.mp my with rfl|p
      · exact Nat.le_refl _
      exact Nat.le_trans k (b y p)
    refine ⟨x,List.mem_cons_of_mem _ m,?_⟩
    intro y my
    rcases List.mem_cons.mp my with rfl|p
    · omega
    · exact b y p

theorem unionBound (E : List V) (k : Nat) (L : Family V)
    (hit : ∀ S ∈ L, ∃ y ∈ E, S y)
    (small : ∀ y ∈ E, (L.filter fun S => decide (S y)).length ≤ k) :
    L.length ≤ E.length*k := by
  induction E generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons a l => have := hit a (by simp); simp at this
  | cons x xs ih =>
    let p := fun S : V → Prop => decide (S x)
    let M := L.filter fun S => !(p S)
    have v : M.length ≤ xs.length*k := by
      apply ih M
      · intro S m
        obtain ⟨a,b⟩ := List.mem_filter.mp m
        obtain ⟨y,t,u⟩ := hit S a
        rcases List.mem_cons.mp t with rfl|e
        · simp [p,u] at b
        · exact ⟨y,e,u⟩
      · intro y t
        have sub : M.Sublist L := List.filter_sublist
        exact Nat.le_trans (sub.filter _).length_le (small y (List.mem_cons_of_mem _ t))
    have u : (L.filter p).length ≤ k := small x (by simp)
    rw [partition L p,List.length_cons,Nat.succ_mul]
    unfold M at v; omega

noncomputable def inside (D : List V) (P : V → Prop) := D.filter fun x => decide (P x)
theorem splitLen (D : List V) (P : V → Prop) :
    (inside D P).length + (inside D (fun x => ¬ P x)).length = D.length := by
  induction D with
  | nil => rfl
  | cons x xs ih =>
    unfold inside at *
    by_cases m : P x <;> simp [m] at ih ⊢ <;> omega

theorem bound {G : Graph V} (s : Simple G) (D : List V) {U : V → Prop}
    (enum : ∀ z, U z ↔ z ∈ D) : Cap G U (g D.length) := by
  suffices main : ∀ n, ∀ D : List V, D.length = n → ∀ U : V → Prop,
      (∀ z, U z ↔ z ∈ D) → Cap G U (g n) from main _ D rfl _ enum
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D len U en L nd ok
    by_cases e : D = []
    · subst D
      simp at len
      subst n
      have emp (S) (m : S ∈ L) : S = fun _ => False := by
        funext y; apply propext
        exact ⟨fun h => List.not_mem_nil ((en y).mp ((ok S m).1 y h)),False.elim⟩
      match L with
      | [] | [_] => simp [g]
      | a::b::l =>
        exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl
          ((emp a (by simp)).trans (emp b (by simp)).symm)))).elim
    let N := fun x => inside D (Near G x)
    obtain ⟨v,hv,mn⟩ := minimum (fun x => (N x).length) e
    have hit : ∀ S ∈ L, ∃ y ∈ N v, S y := by
      intro S m
      rcases (ok S m).2.2 v ((en v).mpr hv) with a|⟨y,t,h⟩
      · exact ⟨v, List.mem_filter.mpr ⟨hv,by simp [Near]⟩,a⟩
      exact ⟨y,List.mem_filter.mpr ⟨(en y).mp ((ok S m).1 _ t),by simp [Near,h]⟩,t⟩
    have pos : 0 < (N v).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hv,by simp [Near]⟩ : v ∈ N v)
    have l := splitLen D (Near G v)
    change (N v).length + _ = _ at l
    apply Nat.le_trans _ (show (N v).length * g (n-(N v).length) ≤ g n from
      Nat.le_trans (mul _ _) (up (by omega)))
    apply unionBound _ _ _ hit
    intro w m
    have k : (N v).length ≤ (N w).length := mn w (List.mem_filter.mp m).1
    let W := inside D (fun z => ¬Near G w z)
    have z : (N w).length + W.length = D.length := splitLen D _
    have q : ∀ i, Away G U w i ↔ i ∈ W := by
      intro i
      simp [Away,W,inside,Near,en,Ne]
      exact fun _ _ => not_congr eq_comm
    have cap := ih W.length (by omega) W rfl _ q
    apply Nat.le_trans _ (up (show W.length ≤ n-(N v).length by omega))
    apply project (nd.sublist List.filter_sublist) cap (drop w)
    · intro S t
      obtain ⟨a,b⟩ := List.mem_filter.mp t
      exact remove s (of_decide_eq_true b) (ok S a)
    · intro S t T r f
      exact injective (of_decide_eq_true (List.mem_filter.mp t).2)
        (of_decide_eq_true (List.mem_filter.mp r).2) f

#print axioms bound
end MoonBound

namespace MoonBound
open Pivot FivePoint
open scoped Classical
variable {V : Type} {G A B : Graph V} {U : V → Prop} {D : List V}

theorem restrictCap (s : Simple G) (h : ∀ x, U x → x ∈ D) :
    Cap G U (g D.length) := by
  have m : ∀ x, U x ↔ x ∈ inside D U := by
    intro x; simp [inside]; exact fun u => h _ u
  intro F nd ok
  exact Nat.le_trans (bound s _ m F nd ok) (up List.filter_sublist.length_le)

theorem single (s : Simple G) (all : ∀ x, x ∈ D) (x : V) :
    Cap G (fun z => z ≠ x) (g (D.length-1)) := by
  rw [← List.length_erase_of_mem (all x)]
  exact restrictCap s (fun z ne => (List.mem_erase_of_ne ne).mpr (all z))

theorem four (s : Simple G) (all : ∀ x, x ∈ D)
    (U : V → Prop) (q : ExcludesFour U) : Cap G U (g (D.length-4)) := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,i,j,k,l⟩ := q
  let cut := (((D.erase a).erase b).erase c).erase d
  have m : ∀ x, U x → x ∈ cut := by
    intro x u
    have h : x ≠ a := by rintro rfl; contradiction
    have h' : x ≠ b := by rintro rfl; contradiction
    have h'' : x ≠ c := by rintro rfl; contradiction
    have h''' : x ≠ d := by rintro rfl; contradiction
    unfold cut
    rw [List.mem_erase_of_ne h''',List.mem_erase_of_ne h'',List.mem_erase_of_ne h',List.mem_erase_of_ne h]
    exact all x
  have len : cut.length = D.length - 4 := by
    unfold cut
    rw [List.length_erase_of_mem (by rw [List.mem_erase_of_ne (Ne.symm cd), List.mem_erase_of_ne (Ne.symm bd), List.mem_erase_of_ne (Ne.symm ad)]; apply all),
      List.length_erase_of_mem (by rw [List.mem_erase_of_ne (Ne.symm bc), List.mem_erase_of_ne (Ne.symm ac)]; apply all),
      List.length_erase_of_mem (by rw [List.mem_erase_of_ne (Ne.symm ab)]; apply all),List.length_erase_of_mem (all a)]
    omega
  rw [← len]; exact restrictCap s m

theorem newBound (a : Simple A) (all : ∀ x, x ∈ D) {E : List (V × V)}
    (u : Updated A B E) {L R : Family V} (d : Diff A B L R) :
    L.length ≤ g (D.length-1) ∨ L.length ≤ E.length*g (D.length-4) :=
  newCount a u (single a all) (four a all) d

theorem capFull (s : Simple G) (all : ∀ x, x ∈ D) : Cap G full (g D.length) :=
  restrictCap s (fun x _ => all x)

theorem ratio (n : Nat) (n5 : 5 ≤ n) :
    (3*g (n-1) ≤ 2*g n ∧ 9*g (n-4) ≤ 2*g n) ∨
    (4*g (n-1) ≤ 3*g n ∧ 4*g (n-4) ≤ g n ∧ n%3=1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 | 6 | 7 | 8 => decide
    | m+9 =>
      have z := ih (m+6) (by omega) (by omega)
      rw [show m+9-1=m+6-1+3 by omega, show m+9-4=m+6-4+3 by omega,
          plus (m+6-1) (by omega),plus (m+6-4) (by omega),plus (m+6) (by omega)]
      omega

theorem threeEdges (a : Simple A) (b : Simple B) (all : ∀ x, x ∈ D)
    (n : 5 ≤ D.length) {E : List (V × V)} (u : Updated A B E) (k : E.length ≤ 3)
    {L R : Family V} (d : Diff A B L R) :
    (D.length%3 ≠ 1 → 3*(L.length+R.length) ≤ 5*g D.length) ∧
    4*(L.length+R.length) ≤ 7*g D.length := by
  rcases ratio _ n with ⟨p,q⟩|⟨p,q,e⟩
  · have := three02 a u (single a all) (four a all) (capFull b all) p q k d
    omega
  · have := three1 a u (single a all) (four a all) (capFull b all) p q k d
    omega

#print axioms threeEdges
end MoonBound
