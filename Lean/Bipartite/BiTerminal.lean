import BiHistory

namespace BiStream
open BiBoundary BiLoss Cone BlockTools ButterflyBlock
open TimeWire.Stream (two)
variable {R C : Type} {I G H : Mat R C} {x a : R} {y b j k : C}

/- A two-neighbor probe can stop on any two different cross cells.
   Failure implies that the new full row is a singleton on its left shore. -/
def probePair (G : Mat R C) (x : R) (y j k : C) :=
  ∃ i a, cross G x y (i,j) ∧ cross G x y (a,k)

def stops (G : Mat R C) (x : R) (y : C) :=
  ∃ j k, G x j ∧ G x k ∧ j ≠ k ∧ ¬probePair G x y j k

theorem accept (m : ¬G x y) (h : chain G x y) (d : j ≠ k)
    (p : probePair G x y j k) : atLevel (add G x y) 2 x y := by
  obtain ⟨i,a,u,v⟩ := p
  exact (newCell m h).mpr (two u v (fun e => d (congrArg Prod.snd e)))

theorem singleton (s : stops G x y) :
    closed (add G x y) (fun i => i = x) (add G x y x) := by
  obtain ⟨j,k,u,v,_,f⟩ := s
  constructor
  · apply DeltaFamily.antisym
    · rintro _ rfl _ e; exact e
    · intro i l
      apply Classical.byContradiction
      intro ne
      have e : ∀ t, add G x y x t → G i t := fun t g =>
        (l t g).resolve_right (fun q => ne q.1)
      have iy := e y (.inr ⟨rfl,rfl⟩)
      exact f ⟨i,i,⟨iy,u,e j (.inl u)⟩,⟨iy,v,e k (.inl v)⟩⟩
  · apply DeltaFamily.antisym
    · rintro _ h _ rfl; exact h
    · exact fun _ h => h x rfl

theorem finalRow (s : stops G x y) (p : History (add G x y) H) :
    H x = add G x y x := by
  have e := p.keeps (singleton s)
  apply DeltaFamily.antisym
  · intro b q
    rw [e.2]
    rintro _ rfl
    exact q
  · exact p.inc x

theorem terminal (s : stops G x y) (t : stops (BiLoss.flip G) y x)
    (p : History (add G x y) H) :
    H x = add G x y x ∧ BiLoss.flip H y = BiLoss.flip (add G x y) y := by
  have r := p.reverse
  rw [←flipEdit] at r
  exact ⟨finalRow s p,by rw [←flipEdit]; exact finalRow t r⟩

/- No later insertion can be charged to either endpoint of this scan.
   Thus one earlier cell can be read in at most one scan per shore. -/
theorem disjointScans (s : stops G x y) (t : stops (BiLoss.flip G) y x)
    (p : History (add G x y) (add H a b)) (m : ¬H a b)
    (before : ∀ i j, add G x y i j → H i j) :
    a ≠ x ∧ b ≠ y := by
  obtain ⟨u,v⟩ := terminal s t p
  constructor
  · rintro rfl
    have w : add H a b a b := .inr ⟨rfl,rfl⟩
    rw [u] at w
    exact m (before _ _ w)
  · rintro rfl
    have w : BiLoss.flip (add H a b) b a := .inr ⟨rfl,rfl⟩
    rw [v] at w
    exact m (before _ _ w)

def limited (G : Mat R C) (x : R) (y j : C) :=
  ¬protectedEnd G x ∧ G x j ∧ ∃ i, common (BiLoss.flip G) y j i

theorem limitedIff (l : spare G x y) : limited G x y j ↔ weakHit G x y j := by
  unfold limited weakHit
  rw [localTest l]
  exact ⟨fun ⟨a,b,i,u,v⟩ => ⟨a,i,u,b,v⟩,
    fun ⟨a,i,u,b,v⟩ => ⟨a,b,i,u,v⟩⟩

def passed (I G : Mat R C) (x : R) (y : C) :=
  Many 2 (cross I x y) ∨ scan I G x y ∨ scan (BiLoss.flip I) (BiLoss.flip G) y x

/-- The complete layer after the edit, with the original base I fixed
    across all rebuilds. The three possible updates are the new cell
    and the two short endpoint lists, with at most one old change. -/
theorem maintain (p : History I G) (m : ¬G x y) (h : few (add G x y) x y)
    (t : intact G x y) (a : R) (b : C) :
    atLevel (add G x y) 2 a b ↔ atLevel G 2 a b ∨
      (passed I G x y ∧ ((a = x ∧ b = y) ∨ (a = x ∧ limited G x y b) ∨
        (b = y ∧ limited (BiLoss.flip G) y x a))) := by
  obtain ⟨l,r⟩ := (backups m).mp t
  have c := nested h
  have pass : passed I G x y ↔ Many 2 (cross G x y) :=
    (bornLookup p m c).symm.trans (newCell m c)
  rw [pass,limitedIff l,limitedIff r]
  constructor
  · intro z
    by_cases old : atLevel G 2 a b
    · exact .inl old
    right
    rcases levelGood.1 _ _ z with e|⟨rfl,rfl⟩
    · obtain ⟨w,u⟩ := (locate m l r c).mp ⟨e,z,old⟩
      exact ⟨w,.inr u⟩
    · exact ⟨(newCell m c).mp z,.inl ⟨rfl,rfl⟩⟩
  · rintro (z|⟨w,⟨rfl,rfl⟩|u⟩)
    · exact liftOld z
    · exact (newCell m c).mpr w
    · exact ((locate m l r c).mpr ⟨w,u⟩).2.1
end BiStream
