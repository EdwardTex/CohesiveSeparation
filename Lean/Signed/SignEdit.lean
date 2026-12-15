import NetDelta
import SignedMax
import MoonBound

namespace SignEdit
open Layers SignCover DeltaFamily NetDelta
variable {V : Type} {G s t : Rel V} {x y : V} {A S : SetOf V}

def common (G : Rel V) (x y z : V) :=
  z ≠ x ∧ z ≠ y ∧ G x z = true ∧ G y z = true
def side (G s : Rel V) (x y z : V) :=
  common G x y z ∧ s x z = (s x y ^^ s y z)

def link (G s : Rel V) (x y : V) : Family V := fun A =>
  sub A (side G s x y) ∧ ∀ a, A a → ∀ b, A b → a ≠ b →
    G a b = true ∧ s x b = (s x a ^^ s a b)
def add (x y : V) (A : SetOf V) : SetOf V := fun z => z = x ∨ z = y ∨ A z
def rest (x y : V) (S : SetOf V) : SetOf V := fun z => S z ∧ z ≠ x ∧ z ≠ y

theorem read (h : BalancedClique G s S) (a : S x) (b : S y) (n : x ≠ y) :
    link G s x y (rest x y S) := by
  obtain ⟨g,f,p⟩ := h
  have law (u v : V) (m : S u) (l : S v) (i : x ≠ u) (j : x ≠ v) (d : u ≠ v) :
      s x v = (s x u ^^ s u v) := by
    have e := p u m v l d
    rw [p x a u m i,p x a v l j] at e
    cases h : f x <;> simp [h] at e <;> exact e
  constructor
  · rintro z ⟨m,i,j⟩
    exact ⟨⟨i,j,g _ a _ m i.symm,g _ b _ m j.symm⟩,law y z b m n i.symm j.symm⟩
  · rintro u ⟨m,i,_⟩ v ⟨l,j,_⟩ d
    exact ⟨g _ m _ l d,law u v m l i.symm j.symm d⟩

theorem write (a : Sym G) (b : Sym s) (e : G x y = true) (n : x ≠ y)
    (h : link G s x y A) : BalancedClique G s (add x y A) := by
  classical
  let f := fun z => if z = x then false else s x z
  have pair (u v : V) (p : add x y A u) (q : add x y A v) (i : u ≠ v) :
      G u v = true ∧ f v = (f u ^^ s u v) := by
    have rev (u v) (z : G v u = true ∧ f u = (f v ^^ s v u)) :
        G u v = true ∧ f v = (f u ^^ s u v) := by
      rw [a u v,b u v,z.2]
      exact ⟨z.1,by simp⟩
    rcases p with rfl|rfl|p <;> rcases q with rfl|rfl|q
    · contradiction
    · simp [f,i.symm,e]
    · simp [f,i.symm,(h.1 _ q).1.2.2.1]
    · apply rev; simp [f,i,e]
    · contradiction
    · obtain ⟨⟨k,_,_,g⟩,v⟩ := h.1 _ q
      simp [f,n.symm,k,g,v]
    · apply rev; simp [f,i,(h.1 _ p).1.2.2.1]
    · apply rev
      obtain ⟨⟨k,_,_,g⟩,j⟩ := h.1 _ p
      simp [f,n.symm,k,g,j]
    · simpa [f,(h.1 _ p).1.1,(h.1 _ q).1.1] using h.2 _ p _ q i
  exact ⟨fun _ u _ v i => (pair _ _ u v i).1,f,fun _ u _ v i => (pair _ _ u v i).2⟩

theorem recover (p : S x) (q : S y) : add x y (rest x y S) = S := by
  funext z; simp only [add,rest]; apply propext; grind

theorem maximalIff (a : Sym G) (b : Sym s) (e : G x y = true) (n : x ≠ y)
    (p : S x) (q : S y) :
    maximal (BalancedClique G s) S ↔ maximal (link G s x y) (rest x y S) := by
  constructor
  · intro m
    refine ⟨read m.1 p q n,?_⟩
    intro B r u z l
    have j : sub S (add x y B) := by
      conv => lhs; rw [←recover p q]
      exact fun _ d => d.imp_right (fun v => v.imp_right (u _))
    exact ⟨m.2 _ (write a b e n r) j _ (.inr (.inr l)),(r.1 _ l).1.1,(r.1 _ l).1.2.1⟩
  · intro m
    refine ⟨recover p q ▸ write a b e n m.1,?_⟩
    intro T r u z l
    by_cases v : z = x
    · exact v.symm ▸ p
    by_cases w : z = y
    · exact w.symm ▸ q
    exact (m.2 _ (read r (u _ p) (u _ q) n)
      (fun i h => ⟨u i h.1,h.2⟩) _ ⟨l,v,w⟩).1

structure Flip (s t : Rel V) (x y : V) : Prop where
  diff : s x y ≠ t x y
  fix : ∀ u v, ¬(u = x ∧ v = y) → ¬(u = y ∧ v = x) → s u v = t u v

theorem partition (h : Flip s t x y) {z : V} (c : common G x y z) :
    side G s x y z ↔ ¬side G t x y z := by
  have d := h.diff
  have k := h.fix x z (fun u => c.2.1 u.2) (fun u => c.1 u.2)
  have l := h.fix y z (fun u => c.2.1 u.2) (fun u => c.1 u.2)
  simp only [side,c,true_and,k,l]
  cases p : s x y <;> cases q : t x y <;> cases t x z <;> cases t y z <;> simp_all

theorem incompatible (h : Flip s t x y) (n : x ≠ y)
    (a : BalancedClique G s S) (p : S x) (q : S y)
    {z : V} (m : rest x y S z) : ¬BalancedClique G t S := by
  intro b
  have u := (read a p q n).1 _ m
  exact (partition h u.1).mp u ((read b p q n).1 _ m)

theorem same (h : Flip s t x y) (a : ¬(S x ∧ S y)) :
    BalancedClique G s S ↔ BalancedClique G t S := by
  have v (f) (k : Consistent s S f) : Consistent t S f :=
    (tagChange k).mpr (by intro u p v q _; apply h.fix <;> grind)
  constructor
  · rintro ⟨g,f,k⟩; exact ⟨g,f,v f k⟩
  · rintro ⟨g,f,k⟩
    exact ⟨g,f,(tagChange k).mpr (by intro u p w q _; symm; apply h.fix <;> grind)⟩

open MoonBound
theorem sumBound (a b : Nat) (u : 0 < a) (v : 0 < b) : g a + g b ≤ g (a+b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    match a with
    | 0 => omega
    | 1 =>
      have grow (b : Nat) (l : 0 < b) : g b + 1 ≤ g (b+1) := by
        induction b using Nat.strongRecOn with
        | ind b hb =>
          match b with
          | 0 => omega
          | 1 | 2 | 3 | 4 => decide
          | k+5 =>
            have := hb (k+2) (by omega) (by omega)
            change g (k+2)+1 ≤ g (k+3) at this
            change 3*g (k+2)+1 ≤ 3*g (k+3)
            omega
      rw [Nat.add_comm 1 b,Nat.add_comm (g 1)]
      exact grow b v
    | k+2 =>
      by_cases i : b = 1
      · subst b
        have := ih 1 (by omega) (k+2) (by omega) (by omega)
        rwa [Nat.add_comm (g 1),Nat.add_comm 1] at this
      have h := two (k+2)
      have q := two b
      have w := up (m:=k+2+2) (n:=k+2+b) (by omega)
      have z := up (m:=b+2) (n:=k+2+b) (by omega)
      omega
end SignEdit
