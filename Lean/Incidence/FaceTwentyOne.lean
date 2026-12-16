import FaceMiddle

namespace FaceTwentyOne
open FaceMiddle
open DeltaFamily FaceCount FaceProduct Cone FaceDouble FaceMass FaceReturns
open FaceCube (used)
open FaceAnchor (tour)
open FaceSides (pair inside twins)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C : Family V}
  {G : V → V → Prop} {W : SetOf V} {x y z a b c : V} {k : Nat}

theorem neighbor (s : Site D Ω C G 3 k) (i : used C x) : ∃ y, edge C x y := by
  obtain ⟨W,w,a⟩ := i
  obtain ⟨y,b,c⟩ := gap (D:=D) (A:=put (FaceBlocks.nil V) x) (B:=W)
    (by rw [FaceSides.one s.g,s.len _ w]; decide)
  exact ⟨y,fun e => c (.inr e.symm),W,w,a,b⟩

theorem separate (s : Site D Ω C G 3 k) (l : x ≠ y)
    (i : third C x y a) (j : third C x y b)
    (d : (G y a ∧ G y b) ∨ (G a y ∧ G b y)) : ¬third C x a b := by
  intro t
  obtain ⟨W,u,r,f,g⟩ := t.2.2
  have h := (s.ok W u).1.2
  rcases dir s (join (swap t)) with e|e
  · rcases conflict s l i j e with p|p
    · exact s.asym _ _ e (h _ _ _ g r f p.1 p.2)
    exact d.elim (fun q => s.asym _ _ q.2 p.1) (fun q => s.asym _ _ q.1 p.2)
  rcases conflict s l j i e with p|p
  · exact s.asym _ _ e (h _ _ _ f r g p.1 p.2)
  exact d.elim (fun q => s.asym _ _ q.1 p.1) (fun q => s.asym _ _ q.2 p.2)

theorem degree (s : Site D Ω C G 3 k) (i : used C x) :
    k+(k+1)/2 ≤ num D (edge C x) := by
  obtain ⟨y,p⟩ := neighbor s i
  let L := fun v => third C x y v ∧ G y v
  let R := fun v => third C x y v ∧ G v y
  have h : k ≤ num D L + num D R := by
    apply Nat.le_trans (counts s p).2
    apply Mass.union
    intro v _ t
    exact (dir s (join (swap t))).imp (fun u => ⟨t,u⟩) (fun u => ⟨t,u⟩)
  have pick (A : SetOf V) (l : sub A (third C x y))
      (d : ∀ a b, A a → A b → (G y a ∧ G y b) ∨ (G a y ∧ G b y))
      (b : 0 < num D A) : k+num D A ≤ num D (edge C x) := by
    obtain ⟨a,t,_⟩ := gap (D:=D) (A:=FaceBlocks.nil V) (B:=A) (by rwa [FaceBlocks.zero])
    apply Nat.le_trans (Nat.add_le_add_right (counts s (join (l a t))).2 _)
    exact Mass.disj D (fun v _ w u => separate s p.1 (l a t) (l v u) (d _ _ t u) w)
      (fun _ _ => join) (fun v _ u => join (l v u))
  by_cases b : k=0
  · simp [b]
  by_cases q : (k+1)/2 ≤ num D L
  · have := pick L (fun _ j => j.1) (fun _ _ u v => .inl ⟨u.2,v.2⟩) (by omega)
    omega
  have := pick R (fun _ j => j.1) (fun _ _ u v => .inr ⟨u.2,v.2⟩) (by omega)
  omega

theorem pairSum (s : Site D Ω C G 3 k) (x : V) :
    sum D (fun y => num Ω (rows C (pair x y)) * (if edge C x y then 1 else 0)) =
      num Ω (pin C x)*2 := by
  have l : fixed D (pin C x) (put (FaceBlocks.nil V) x) 2 :=
    fun _ t => ⟨fun _ u => u.elim False.elim (fun e => e.symm ▸ t.2),
      by rw [FaceSides.one s.g,s.len _ t.1]⟩
  rw [← balance D Ω l]
  congr 1; funext y
  by_cases t : edge C x y
  · have e : step (pin C x) (put (FaceBlocks.nil V) x) y=rows C (pair x y) := by
      refine antisym (fun _ i => ⟨i.1.1,fun _ b => (inside.mp b).elim
        (fun e => e.symm ▸ i.1.2) (fun e => e.symm ▸ i.2.1)⟩) ?_
      exact fun _ i => ⟨⟨i.1,i.2 _ (inside.mpr (.inl rfl))⟩,i.2 _ (inside.mpr (.inr rfl)),
        fun c => c.elim False.elim t.1.symm⟩
    rw [e,if_pos t,Nat.mul_one]
  rw [if_neg t,Nat.mul_zero]
  symm; apply empty
  rintro W ⟨⟨p,u⟩,v,r⟩
  exact t ⟨fun e => r (.inr e.symm),W,p,u,v⟩

theorem atPoint (s : Site D Ω C G 3 k) (x : V) (i : used C x) (hk : 2 ≤ k) :
    (k+(k+1)/2)*k ≤ num Ω (pin C x)*2 ∧
    (num D (used C) ≤ 2*k+1 → num Ω (pin C x)*2=num D (edge C x)*k) := by
  rw [← pairSum s x]
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_right k (degree s i))
    rw [←indicator,←scale]
    apply FaceMass.compare
    intro y
    by_cases j : edge C x y
    · have a := counts s j
      rw [if_pos j,Nat.one_mul,Nat.mul_one,←a.1]; exact a.2
    simp [j]
  intro t
  rw [←indicator,←scale]
  congr 1; funext y
  by_cases j : edge C x y
  · rw [if_pos j,Nat.one_mul,Nat.mul_one,←(counts s j).1]
    exact (regular s j hk).2 t
  simp [j]

theorem bound (s : Site D Ω C G 3 3) (i : ∃ W, C W) : 21 ≤ num Ω C := by
  have l : fixed D C (FaceBlocks.nil V) 3 :=
    fun _ u => ⟨fun _ v => v.elim,by rw [FaceBlocks.zero,s.len _ u]⟩
  obtain ⟨W,w⟩ := i
  obtain ⟨x,t,_⟩ := gap (D:=D) (A:=FaceBlocks.nil V) (B:=W)
    (by rw [FaceBlocks.zero,s.len _ w]; decide)
  obtain ⟨y,e⟩ := neighbor s ⟨W,w,t⟩
  have := (regular s e (by decide)).1
  by_cases h : num D (used C) ≤ 7
  · have u (a) (j : used C a) : 9 ≤ num Ω (pin C a) := by
      have p := atPoint s a j (by decide)
      have := p.2 h
      omega
    have := transfer D Ω l u (fun _ _ q => q.elim)
    omega
  have u (a) (j : used C a) : 8 ≤ num Ω (pin C a) := by
    have := (atPoint s a j (by decide)).1
    omega
  have := transfer D Ω l u (fun _ _ q => q.elim)
  omega

open FaceLink FaceBranch

theorem promotion {X : SetOf V} (g : Ground D) (asym : ∀ a b, G a b → ¬G b a)
    (cap : limit D 3 (link (tour G) X))
    (c : gain (tour G) D X (num D X+2) (num D X+3) 3) :
    Many 21 (birth (tour G) X) := by
  obtain ⟨Ω,o⟩ := ground g
  obtain ⟨_,s,i,l⟩ := FaceDirectedRate.extractSite (d:=2) g o asym cap (by decide : 2 ≤ 3) c
  exact (many o).mpr (Nat.le_trans (bound s i) l)

end FaceTwentyOne
