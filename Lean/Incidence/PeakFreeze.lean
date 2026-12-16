import PeakProbe

/- Sufficient protection at each threshold. Even if a later edit
   increases the raw support of an old edge, its level cannot move. -/
namespace PeakFreeze
open BiBoundary BiLoss Cone BlockTools ButterflyBlock
variable {R C : Type} {G : Mat R C} {x : R} {y : C} {k : Nat}

def ready (G : Mat R C) (x : R) (y : C) (k : Nat) :=
  ∀ i j, oldPart G x y i j → atLevel G k i j

theorem stable (w : Many k (fly (add G x y) x y) → ready G x y k) :
    ¬gain G x y k := by
  intro h
  obtain ⟨t,i,j,u,v⟩ := necessary h
  exact v (w t i j u)

theorem exactLevel (w : ready G x y k) :
    atLevel (add G x y) k x y ↔ Many k (fly (add G x y) x y) := by
  constructor
  · intro e
    exact mono (fun _ t => flySub levelGood.1 t) (levelGood.2 _ _ e)
  intro t
  let D := add (atLevel G k) x y
  have l : ∀ i j, atLevel G k i j → D i j := fun _ _ h => .inl h
  refine ⟨D,⟨fun i j h => h.elim (fun u => .inl (levelGood.1 i j u)) Or.inr,?_⟩,
    .inr ⟨rfl,rfl⟩⟩
  rintro i j (p|⟨rfl,rfl⟩)
  · exact mono (fun _ f => flySub l f) (levelGood.2 _ _ p)
  apply mono _ t
  rintro ⟨a,b⟩ ⟨u,v,d,e,f⟩
  have q : G i b := d.resolve_right (fun z => v z.2.symm)
  have r : G a j := e.resolve_right (fun z => u z.1.symm)
  have s : G a b := f.resolve_right (fun z => u z.1.symm)
  exact ⟨u,v,l _ _ (w _ _ ⟨q,.inl rfl,.inr q⟩),l _ _ (w _ _ ⟨r,.inr r,.inl rfl⟩),
    l _ _ (w _ _ ⟨s,.inr r,.inr q⟩)⟩

/- a is the number of full rows, d the width, t the number of
   previous writes, g the number of extra rows covering only writes. -/
def load (a d t g : Nat) := a * (d+t) + g*t

theorem descending {a b d t g : Nat} (drop : b < a) (wide : b + g < d) :
    load b d (t+1) g < load a d t g := by
  have h := Nat.mul_le_mul_right (d+t) (show b+1 ≤ a from drop)
  rw [Nat.add_mul,Nat.one_mul] at h
  simp only [load,← Nat.add_assoc, Nat.mul_succ]
  omega

theorem margin {n : Nat} (p : 0 < n) :
    load (3*n) (6*n) 0 (3*n) ≤ (3*n+1)*(6*n-1) ∧
    load (3*n) (6*n) 0 (3*n) ≤ (2*n)*(10*n) := by
  simp only [load,Nat.add_zero,Nat.mul_zero,Nat.mul_sub,Nat.mul_one,Nat.add_mul,
    Nat.one_mul,Nat.mul_assoc, Nat.mul_left_comm n 6, Nat.mul_left_comm n 10]
  omega

end PeakFreeze
