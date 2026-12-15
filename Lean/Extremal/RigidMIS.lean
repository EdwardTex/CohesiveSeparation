import Mass
open Pivot FivePoint MoonBound Mass
open scoped Classical
namespace RigidMIS
variable {V : Type} {A B : Graph V} {L R : Family V} {D : List V} {x y : V}

theorem ns (a : Simple A) {x y : V} (e : Near A x y) : Near A y x :=
  e.elim (fun t => .inl t.symm) (fun t => .inr (a.sym _ _ t))

theorem hit (_a : Simple A) (f : IsFam A D L) (m : x ∈ D) {S : V → Prop} (s : S ∈ L) :
    ∃ y ∈ D, Near A x y ∧ S y := by
  rcases (f.2 _ s).2.2 x m with p|⟨y,t,h⟩
  · exact ⟨x,m,.inl rfl,p⟩
  exact ⟨y,(f.2 _ s).1 _ t,.inr h,t⟩

theorem uniq (_nd : D.Nodup) {P : V → Prop} (l : num D P ≤ 1)
    (m : x ∈ D) (p : P x) (n : y ∈ D) (q : P y) : x=y := by
  apply Classical.byContradiction; intro ne
  have t : num D (fun z => z=y) + 1 ≤ num D P := by
    apply strict m p ne; rintro _ _ rfl; exact q
  have := one (P:=fun z => z=y) n rfl
  omega

theorem splitAt (a : Simple A) (f : IsFam A D L) (_nd : D.Nodup)
    (m : x ∈ D) (n : y ∈ D) (e : Near A x y)
    {k j : Nat} (low : ∀ z ∈ D, Near A x z → k ≤ cn D A z)
    (sy : j ≤ num D (fun z => Near A y z ∨ Near A x z)) :
    L.length ≤ (cn D A x-1)*g (D.length-k) + g (D.length-j) := by
  let Q := fun z => Near A x z ∧ z ≠ y
  let P := fun S : V → Prop => ∃ z ∈ D, Q z ∧ S z
  have b : num D Q ≤ cn D A x - 1 := by
    have t := strict (P:=Q) n e (by simp [Q]) (fun _ _ h => h.1)
    unfold cn; omega
  have l : num L P ≤ num D Q * g (D.length-k) := by
    apply massCover L (inside D Q) P (fun z S => S z)
    · rintro S _ ⟨z,u,v,w⟩; exact ⟨z,mem.mpr ⟨u,v⟩,w⟩
    intro z t
    obtain ⟨u,v⟩ := mem.mp t
    exact Nat.le_trans (mono L (fun _ _ h => h.2)) (Mass.take a f (low z u v.1))
  have yes (S) (s : S ∈ L) (q : ¬P S) : S y := by
    obtain ⟨z,u,v,w⟩ := hit a f m s
    by_cases r : z=y
    · exact r ▸ w
    exact (q ⟨z,u,⟨v,r⟩,w⟩).elim
  have right : num L (fun S => ¬P S) ≤ g (D.length-j) := by
    apply mask a f _ _ sy
    intro S s p T t q z u h
    rcases h with v|v
    · exact (sel f s (yes S s p) v).trans (sel f t (yes T t q) v).symm
    by_cases r : z=y
    · subst z; exact iff_of_true (yes S s p) (yes T t q)
    exact iff_of_false (fun w => p ⟨z,u,⟨v,r⟩,w⟩) (fun w => q ⟨z,u,⟨v,r⟩,w⟩)
  rw [Mass.split L P]
  exact Nat.add_le_add (Nat.le_trans l (Nat.mul_le_mul_right _ b)) right

-- Smooth padding keeps all differences valid down to zero.
def K (n : Nat) := g (n+6)
theorem Kshift (n : Nat) : K (n+3) = 3*K n := by
  unfold K; rw [show n+3+6=n+6+3 by omega,plus _ (by omega)]
theorem scaled (n : Nat) : 9*g n ≤ K n := by
  have := three n
  unfold K; rw [show n+6=n+3+3 by omega,plus _ (by omega)]; omega
theorem unscale (n : Nat) (h : n ≠ 1) : K n = 9*g n := by
  by_cases b : n=0
  · subst n; decide
  unfold K; rw [show n+6=n+3+3 by omega,plus _ (by omega),plus n (by omega)]; omega
theorem offset {n d : Nat} (h : d ≤ n) : 9*g (n-d) ≤ g (n+6-d) := by
  rw [show n+6-d=n-d+6 by omega]; exact scaled _
def band (n : Nat) (k : Nat) := g (n+6-k)
theorem arith (n : Nat) (r : n%3 ≠ 1) :
    9*(band n 1+band n 4) ≤ 8*K n ∧
    9*(band n 2+band n 3) ≤ 8*K n ∧
    9*(2*band n 3+band n 4) ≤ 8*K n ∧
    9*(4*band n 4) ≤ 8*K n ∧
    9*(2*band n 2) ≤ 8*K n ∨
    (9*(band n 1+band n 4) ≤ 8*K n ∧
    9*(band n 2+band n 3) ≤ 8*K n ∧
    9*(2*band n 3+band n 4) ≤ 8*K n ∧
    9*(4*band n 4) ≤ 8*K n ∧ n%3=2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 2 => decide +revert
    | 1 => omega
    | t+3 =>
      have h := ih t (by omega) (by omega)
      have s (k : Nat) (u : k ≤ 4) : band (t+3) k = 3*band t k := by
        unfold band; rw [show t+3+6-k=t+6-k+3 by omega,plus _ (by omega)]
      rw [Kshift,s 1 (by decide),s 2 (by decide),s 3 (by decide),s 4 (by decide)]
      omega

theorem pointCap (a : Simple A) (f : IsFam A D L) {x : V} (m : x ∈ D) {k : Nat}
    (h : k ≤ cn D A x) : 9*L.length ≤ band D.length 1 + band D.length k := by
  have t := point a f m h
  have p := offset (show 1 ≤ D.length from List.length_pos_of_mem m)
  have q := offset (Nat.le_trans h (maxMass _ _))
  unfold band; omega

def Clean (D : List V) (A : Graph V) :=
  (∀ x ∈ D, cn D A x = 3 ∨ (cn D A x = 2 ∧ D.length%3=2)) ∧
  (∀ x ∈ D, ∀ y ∈ D, Near A x y → ∀ z ∈ D, Near A x z ↔ Near A y z)

theorem rigid (a : Simple A) (nd : D.Nodup) (f : IsFam A D L)
    (r : D.length%3 ≠ 1) (big : 8*K D.length < 9*(9*L.length)) : Clean D A := by
  have ar := arith _ r
  have onele (x : V) (m : x ∈ D) : 2 ≤ cn D A x := by
    apply Classical.byContradiction
    intro bad
    have z : num L (fun S => S x) = L.length := by
      apply fullMass; intro S s
      obtain ⟨y,n,e,p⟩ := hit a f m s
      have eq : x=y := uniq nd (by unfold cn at bad; omega) m (.inl rfl) n e
      exact eq.symm ▸ p
    have t := Mass.take a f (self A m)
    have w := offset (show 1 ≤ D.length from List.length_pos_of_mem m)
    rw [z] at t; unfold band at ar; omega
  have upper (x : V) (m : x ∈ D) : cn D A x ≤ 3 := by
    by_cases h : 4 ≤ cn D A x
    · have := pointCap a f m h; omega
    omega
  have two (x : V) (m : x ∈ D) (k : cn D A x = 2) :
      (∀ y ∈ D, Near A x y → cn D A y = 2) ∧ D.length%3=2 := by
    have low := fun y (n : y ∈ D) (_ : Near A x y) => onele y n
    have v := offset (Nat.le_trans (onele x m) (maxMass _ _))
    have eq (y : V) (n : y ∈ D) (e : Near A x y) : cn D A y = 2 := by
      have i := onele y n
      by_cases j : 3 ≤ cn D A y
      · have z := splitAt a f nd m n e low (Nat.le_trans j (mono D (fun _ _ p => Or.inl p)))
        rw [k] at z
        have w := offset (Nat.le_trans j (maxMass _ _))
        unfold band at ar; omega
      omega
    have z := splitAt a f nd m m (.inl rfl) low
      (Nat.le_trans (onele x m) (mono D (fun _ _ p => Or.inl p)))
    rw [k] at z; unfold band at ar; exact ⟨eq,by omega⟩
  constructor
  · intro x m; have := upper x m; have := onele x m
    by_cases k : cn D A x = 2
    · exact .inr ⟨k,(two x m k).2⟩
    exact .inl (by omega)
  have incl (x : V) (m : x ∈ D) (y : V) (n : y ∈ D) (e : Near A x y) :
      ∀ z ∈ D, Near A x z → Near A y z := by
    intro z u p
    apply Classical.byContradiction
    intro q
    by_cases k : cn D A x = 2
    · have ne : x ≠ y := by rintro rfl; contradiction
      exact False.elim (by
        have zx : z ≠ x := fun t => q (t.symm ▸ ns a e)
        have zy : z ≠ y := by rintro rfl; exact q (.inl rfl)
        have t : 3 ≤ cn D A x := cardList (W:=[x,y,z]) (by simp [ne,Ne.symm zx,Ne.symm zy])
          (by intro v h; simp at h; rcases h with rfl|rfl|rfl <;> assumption)
          (by intro v h; simp at h; rcases h with rfl|rfl|rfl; exact .inl rfl; assumption; assumption)
        omega)
    have t := onele x m
    have j := upper x m
    have low (v : V) (hv : v ∈ D) (b : Near A x v) : 3 ≤ cn D A v := by
      have := onele v hv
      by_cases l : cn D A v = 2
      · exact (k ((two v hv l).1 x m (ns a b))).elim
      omega
    have sz : cn D A y + 1 ≤ num D (fun t => Near A y t ∨ Near A x t) :=
      strict u (.inr p) q (fun _ _ r => .inl r)
    have h := Nat.le_trans (Nat.succ_le_succ (low y n e)) sz
    have w := splitAt a f nd m n e low h
    have d := offset (Nat.le_trans h (maxMass _ _))
    have l := offset (Nat.le_trans (low x m (.inl rfl)) (maxMass _ _))
    rw [show cn D A x=3 by omega] at w
    change L.length ≤ (3-1)*g (D.length-3)+g (D.length-4) at w
    change 9*g (D.length-4) ≤ g (D.length+6-4) at d
    unfold band at ar; omega
  exact fun x m y n e z u => ⟨incl x m y n e z u,incl y n x m (ns a e) z u⟩
end RigidMIS
