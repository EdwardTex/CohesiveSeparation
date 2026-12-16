import StarCache

-- Bounded recovery of a dead leaf's actual ready neighbours.
-- Base entries are explicit. A link goes from an old representative
-- to a centre which became ready in one batch.
namespace StarTrace
open Cone BlockTools

variable {X Y : Type}

structure Log (X Y : Type) where
  adj : X → Y → Prop
  base : X → Y → Prop
  edge : Y → Y → Prop
  born : Y → Nat

variable (G : Log X Y)

def chain (x : X) : Nat → Y → Prop
  | 0,y => G.adj x y ∧ G.base x y
  | k+1,y => G.adj x y ∧ ∃ z, chain x k z ∧ G.edge z y

def valid :=
  ∀ x y, G.adj x y → G.base x y ∨
    ∃ z, G.adj x z ∧ G.edge z y ∧ G.born z < G.born y

def ordered := ∀ z y, G.edge z y → G.born z < G.born y

theorem recover (h : valid G) (x : X) (y : Y) (e : G.adj x y) :
    ∃ k, chain G x k y := by
  suffices ∀ n w, G.born w < n → G.adj x w → ∃ k, chain G x k w from
    this (G.born y + 1) y (by omega) e
  intro n
  induction n with
  | zero => intro w t; omega
  | succ n ih =>
    intro w t a
    rcases h _ _ a with b|⟨z,p,q,d⟩
    · exact ⟨0,a,b⟩
    obtain ⟨k,l⟩ := ih z (by omega) p
    exact ⟨k+1,a,z,l,q⟩

theorem count (h : ordered G) {x : X} {k} {y : Y} (m : chain G x k y) :
    Many (k+1) (fun z => G.adj x z ∧ G.born z ≤ G.born y) := by
  induction k generalizing y with
  | zero => exact ⟨fun _ => y,fun _ => ⟨m.1,Nat.le_refl _⟩,fun i j _ => Fin.ext (by omega)⟩
  | succ k ih =>
    obtain ⟨a,z,c,e⟩ := m
    have b := h _ _ e
    apply mono _ (addOne y (ih c) (fun p => by have := p.2; omega))
    rintro _ (rfl|t)
    · exact ⟨a,Nat.le_refl _⟩
    · exact ⟨t.1,Nat.le_trans t.2 (Nat.le_of_lt b)⟩

theorem lookup (h : valid G) (o : ordered G) {p : Nat} {x : X} (n : ¬ Many p (G.adj x))
    (y : Y) : G.adj x y ↔ ∃ k, k+1 < p ∧ chain G x k y := by
  constructor
  · intro a
    obtain ⟨k,s⟩ := recover G h x y a
    refine ⟨k,?_,s⟩
    exact Nat.lt_of_not_ge (fun l => n (weaken l (mono (fun _ t => t.1) (count G o s))))
  · rintro ⟨k,_,s⟩
    cases k <;> exact s.1

-- Every logged successor covers the first dead neighbour touched
-- by its representative. Neither incidence can disappear.
theorem fan {p : Nat} (z : Y) {x : X} (n : ¬ Many p (G.adj x))
    (stable : ∀ y, G.edge z y → G.adj x y) : ¬ Many p (G.edge z) :=
  fun a => n (mono stable a)

theorem half (p t : Nat) : p / 2 ≤ t ↔ p ≤ t + (t+1) := by omega

theorem cell {p t : Nat} (l : t < p / 2) (r c : Nat) (a : r ≤ 1) (b : c ≤ 1) :
    p ≤ (p - (2*t+2)) + (t+r) + (t+c) ↔ r = 1 ∧ c = 1 := by omega

end StarTrace
