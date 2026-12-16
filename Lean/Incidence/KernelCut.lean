import Std

/- Root selection in the acyclic case. A leaf port has a static child
   test. A moving port has a child with a nonvacuous test. -/
namespace KernelCut

variable {A : Type}

structure Tree (A : Type) where
  k : A → A → Nat
  root : A → Prop
  moving : A → Prop
  existsRoot : ∃ r, root r
  positiveMove : ∀ a, moving a → ∃ b, 0 < k a b

variable (G : Tree A) (t : Nat)

def smallOff (r : A) := ∀ a, a ≠ r → ∀ b, G.k a b ≤ t

def good (r : A) := G.root r ∧ smallOff G t r ∧
  (∀ a, G.moving a → G.k r a / 2 ≤ t) ∧
  (∀ a b, G.moving a → G.moving b → a ≠ b → min (G.k r a) (G.k r b) ≤ t)

def singles (r : A) :=
  (∀ a, G.moving a → G.k r a ≤ t) ∨
  ∃ a, G.moving a ∧ t < G.k r a ∧ G.k r a ≤ t + (t+1) ∧
    ∀ b, G.moving b → b ≠ a → G.k r b ≤ t

theorem halfCase (r : A) :
    good G t r ↔ G.root r ∧ smallOff G t r ∧ singles G t r := by
  classical
  constructor
  · rintro ⟨h,s,m,c⟩
    refine ⟨h,s,?_⟩
    by_cases q : ∀ a, G.moving a → G.k r a ≤ t
    · exact .inl q
    obtain ⟨a,p⟩ := Classical.not_forall.mp q
    have u := Classical.byContradiction (fun no => p (fun z => (no z).elim))
    have b := m a u
    have v : t < G.k r a := Nat.lt_of_not_ge (fun l => p (fun _ => l))
    refine .inr ⟨a,u,v,by omega,?_⟩
    intro z mz ne
    have := c a z u mz (Ne.symm ne)
    omega
  · rintro ⟨h,s,q⟩
    refine ⟨h,s,?_,?_⟩
    · intro a m
      rcases q with u|⟨b,_,_,l,d⟩
      · have := u a m
        omega
      by_cases e : a = b
      · subst a; omega
      have := d a m e
      omega
    · intro a b m mb ne
      rcases q with u|⟨z,_,_,_,d⟩
      · have := u a m
        omega
      by_cases e : a = z
      · subst a
        have := d b mb (Ne.symm ne)
        omega
      have := d a m e
      omega

-- For positive t every upward unit port is already small.
inductive Obstruction : Prop
  | outside (a b : A) : ¬ G.root a → t < G.k a b → Obstruction
  | pair (a b c d : A) : a ≠ c → t < G.k a b → t < G.k c d → Obstruction
  | cross (a b c : A) : G.moving b → G.moving c → b ≠ c → t < G.k a b → t < G.k a c → Obstruction
  | twice (a b : A) : G.moving b → 2*(t+1) ≤ G.k a b → Obstruction

theorem alternatives : (¬ ∃ r, good G t r) ↔ Obstruction G t := by
  classical
  constructor
  · intro no
    by_cases small : ∀ a b, G.k a b ≤ t
    · obtain ⟨r,h⟩ := G.existsRoot
      exact (no ⟨r,(halfCase G t r).mpr
        ⟨h,fun a _ => small a,.inl (fun a _ => small r a)⟩⟩).elim
    obtain ⟨a,h⟩ := Classical.not_forall.mp small
    obtain ⟨b,l⟩ := Classical.not_forall.mp h
    have hi := Nat.lt_of_not_ge l
    by_cases k : G.root a
    · apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨a,k,?_,?_,?_⟩
      · intro c ne d
        exact Nat.le_of_not_gt (fun q => bad (.pair a b c d (Ne.symm ne) hi q))
      · intro c m
        have z : ¬ 2*(t+1) ≤ G.k a c := fun q => bad (.twice a c m q)
        omega
      · intro c d m md ne
        exact Nat.le_of_not_gt (fun q => bad (.cross a c d m md ne (by omega) (by omega)))
    exact .outside a b k hi
  · rintro e ⟨r,k,s,m,c⟩
    have eq : ∀ a b, t < G.k a b → a = r :=
      fun a b l => Classical.byContradiction (fun n => Nat.not_le.mpr l (s a n b))
    cases e with
    | outside a b no l => exact no ((eq a b l).symm ▸ k)
    | pair a b p d ne u v => exact ne ((eq a b u).trans (eq p d v).symm)
    | cross a b d h hd ne u v =>
      have := eq a b u
      subst a
      have := c b d h hd ne
      omega
    | twice a b h l =>
      have := eq a b (by omega)
      subst a
      have := m b h
      omega

theorem discount (p t : Nat) (endPort : Prop) [Decidable endPort] :
    p - (if endPort then 1 else 0) ≤ t ↔
      (p ≤ t ∨ endPort ∧ p ≤ t+1) := by
  by_cases e : endPort <;> simp [e] <;> omega

end KernelCut
