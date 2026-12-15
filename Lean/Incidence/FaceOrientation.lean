import FaceSides

namespace FaceOrientation
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceFront FaceMass FaceSides Cone
open FaceCube (used)
open FaceBlocks (nil)
open FaceAnchor (tour trim)
open Mass (num)
variable {V : Type} {D : List V} {C : Family V} {A T E : SetOf V} {x y z : V} {k : Nat}
  {G : V → V → Prop}

theorem add (asym : ∀ x y, G x y → ¬G y x) (p : tour G T)
    (h : (∀ y, T y → G x y) ∨ (∀ y, T y → G y x)) : tour G (put T x) := by
  constructor
  · rintro a b (i|rfl) (j|rfl) e
    · exact p.1 _ _ i j e
    · exact h.elim (fun t => .inr (t _ i)) (fun t => .inl (t _ i))
    · exact h.elim (fun t => .inl (t _ j)) (fun t => .inr (t _ j))
    exact (e rfl).elim
  have loop (v) : ¬G v v := fun i => asym _ _ i i
  rintro a b c (i|rfl) (j|rfl) (l|rfl) u v
  · exact p.2 _ _ _ i j l u v
  · exact h.elim (fun f => (asym _ _ v (f _ j)).elim) (fun f => f _ i)
  · exact h.elim (fun f => (asym _ _ u (f _ i)).elim) (fun f => (asym _ _ v (f _ l)).elim)
  · exact (loop _ v).elim
  · exact h.elim (fun f => f _ l) (fun f => (asym _ _ u (f _ j)).elim)
  · exact (asym _ _ u v).elim
  · exact (loop _ u).elim
  exact (loop _ u).elim

theorem separate (asym : ∀ x y, G x y → ¬G y x)
    (ok : ∀ T, C T → maximal (link (tour G) E) T)
    (i : adj C x y) (j : adj C x z)
    (h : (G x y ∧ G x z) ∨ (G y x ∧ G z x)) : ¬adj C y z := by
  intro u
  have p := ok _ u.2
  have a : tour G E := FaceAnchor.down _ _ (fun _ t => .inl t) p.1.2
  have r := (FaceAnchor.physical a).mp p.1.2
  have v := (FaceAnchor.physical a).mp (ok _ i.2).1.2
  have good : link (tour G) E (put (pair y z) x) := by
    refine ⟨fun _ t => t.elim (p.1.1 _) (fun e => e.symm ▸
      (ok _ i.2).1.1 x (inside.mpr (.inl rfl))), (FaceAnchor.physical a).mpr ⟨?_,?_⟩⟩
    · exact fun _ t => t.elim (r.1 _) (fun e => e.symm ▸ v.1 x (inside.mpr (.inl rfl)))
    apply add (fun _ _ s t => asym _ _ s.1 t.1) r.2
    have left : FaceAnchor.together G E x y :=
      ⟨_,(ok _ i.2).1.2,fun _ t => .inl t,.inr (inside.mpr (.inl rfl)),.inr (.inr rfl)⟩
    have right : FaceAnchor.together G E x z :=
      ⟨_,(ok _ j.2).1.2,fun _ t => .inl t,.inr (inside.mpr (.inl rfl)),.inr (.inr rfl)⟩
    rcases h with b|b
    · left
      intro l f
      rcases inside.mp f with rfl|rfl
      · exact ⟨b.1,left⟩
      exact ⟨b.2,right⟩
    right
    intro l f
    rcases inside.mp f with rfl|rfl
    · obtain ⟨_,t,q,o,e⟩ := left
      exact ⟨b.1,_,t,q,e,o⟩
    obtain ⟨_,t,q,o,e⟩ := right
    exact ⟨b.2,_,t,q,e,o⟩
  exact (inside.mp (p.2 _ good (fun _ t => .inl t) x (.inr rfl))).elim i.1 j.1

def price (k : Nat) := let c := (k+1)/2; c*k+c*(k-c)

theorem directed (g : Ground D) (asym : ∀ x y, G x y → ¬G y x)
    (l : limit D 2 (link (tour G) E)) (hk : 2 ≤ k)
    (c : cert D 1 2 k (link (tour G) E)) :
    Many (price k) (birth (tour G) E) := by
  obtain ⟨C,s,u⟩ := start (q:=1) g l hk c
  have ok := fun W v => (u W v).1
  apply FaceLink.count.mpr
  apply BlockTools.mono ok
  apply sides s (by omega : 1 ≤ (k+1)/2)
  intro x i
  let L := fun y => adj C x y ∧ G x y
  let R := fun y => adj C x y ∧ G y x
  have b : k ≤ num D L + num D R := by
    apply Nat.le_trans ((many g).mp (neighbors s i))
    apply Mass.union
    intro y _ j
    have t := (ok _ j.2).1.2.1 x y (.inr (inside.mpr (.inl rfl))) (.inr (.inr rfl)) j.1
    exact t.imp (fun a => ⟨j,a⟩) (fun a => ⟨j,a⟩)
  by_cases e : (k+1)/2 ≤ num D L
  · obtain ⟨A,_,j,r⟩ := fill g (r:=(k+1)/2) (A:=nil _) (fun _ t => t.elim)
      (by rw [FaceBlocks.zero]; omega) e
    exact ⟨A,fun _ t => (j _ t).1,fun _ _ t v =>
      separate asym ok (j _ t).1 (j _ v).1 (.inl ⟨(j _ t).2,(j _ v).2⟩),r⟩
  obtain ⟨A,_,j,r⟩ := fill g (r:=(k+1)/2) (A:=nil _) (B:=R) (fun _ t => t.elim)
    (by rw [FaceBlocks.zero]; omega) (by omega)
  exact ⟨A,fun _ t => (j _ t).1,fun _ _ t v =>
    separate asym ok (j _ t).1 (j _ v).1 (.inr ⟨(j _ t).2,(j _ v).2⟩),r⟩

theorem promotion (g : Ground D) (asym : ∀ x y, G x y → ¬G y x)
    (l : limit D 2 (link (tour G) E)) (hk : 2 ≤ k)
    (c : gain (tour G) D E (num D E+1) (num D E+2) k) :
    Many (price k) (birth (tour G) E) :=
  directed g asym l hk (certificate.mp (extract FaceAnchor.down c))
end FaceOrientation
