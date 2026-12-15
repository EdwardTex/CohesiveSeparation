import BiStream

namespace BiStream
open BiBoundary BiLoss Cone BlockTools ButterflyBlock DeltaFamily
variable {R C : Type} {G : Mat R C} {x a b c d : R} {y : C}

private theorem turn {L T} (m : born (BiLoss.flip G) y x L T) :
    born G x y T L := ⟨⟨m.1.2,m.1.1⟩,m.2.2,m.2.1⟩

theorem transposeFew (m : few G x y) : few (BiLoss.flip G) y x := by
  rintro A B D E ⟨a,h⟩ ⟨b,k⟩ ⟨d,l⟩ ⟨e,t⟩
  have eq {U V I J} (u : born (BiLoss.flip G) y x U I)
      (v : born (BiLoss.flip G) y x V J) (w : I = J) : U = V := by
    rw [u.1.1,v.1.1,w]
  rcases m a b d e ⟨A,turn h⟩ ⟨B,turn k⟩ ⟨D,turn l⟩ ⟨E,turn t⟩ with p|p|p|p|p|p
  · exact .inl (eq h k p)
  · exact .inr (.inl (eq h l p))
  · exact .inr (.inr (.inl (eq h t p)))
  · exact .inr (.inr (.inr (.inl (eq k l p))))
  · exact .inr (.inr (.inr (.inr (.inl (eq k t p)))))
  · exact .inr (.inr (.inr (.inr (.inr (eq l t p)))))

/- At a pivot i, filter out every row containing the three saved
   witnesses for i. A subsequent pivot j misses at least one. -/
def desc (G : Mat R C) (x a b : R) :=
  ∃ t, G x t ∧ G a t ∧ ¬G b t

theorem descend (h : few (add G x y) x y) (p : G a y) (q : G b y)
    (e : desc G x a b) : sub (common G x b) (common G x a) := by
  obtain ⟨t,u,v,n⟩ := e
  intro j w
  exact ⟨w.1,(nested h (a,t) (b,j) ⟨p,u,v⟩ ⟨q,w⟩).resolve_right n⟩

theorem trans (h : few (add G x y) x y) (p : G a y) (q : G b y)
    (e : desc G x a b) (f : desc G x b c) : desc G x a c := by
  obtain ⟨j,u,v,n⟩ := f
  exact ⟨j,u,(descend h p q e _ ⟨u,v⟩).2,n⟩

def profile (G : Mat R C) (x : R) (y : C) (i : R) :=
  rows (add G x y) (common (add G x y) x i)

theorem distinct (m : ¬G x y) (e : desc G x a b) :
    profile G x y a ≠ profile G x y b := by
  obtain ⟨t,u,v,n⟩ := e
  intro eq
  have h : profile G x y b b := fun _ z => z.2
  rw [←eq] at h
  exact n ((h t ⟨.inl u,.inl v⟩).resolve_right (fun g => m (g.2 ▸ u)))

theorem threePivots (m : ¬G x y) (h : few (add G x y) x y)
    (p : G a y) (q : G b y) (r : G c y) (s : G d y)
    (e : desc G x a b) (f : desc G x b c) (g : desc G x c d) : False := by
  have introRow (i : R) (t : G i y) : ∃ T, born (add G x y) x y (profile G x y i) T :=
    ⟨_,pairRow (.inr ⟨rfl,rfl⟩) (.inl t)⟩
  have u := trans h p q e f
  have v := trans h q r f g
  rcases h _ _ _ _ (introRow _ p) (introRow _ q) (introRow _ r) (introRow _ s)
      with z|z|z|z|z|z
  · exact distinct m e z
  · exact distinct m u z
  · exact distinct m (trans h p q e v) z
  · exact distinct m f z
  · exact distinct m v z
  · exact distinct m g z

def hits (G : Mat R C) (U : C → Prop) (a : R) (j : C) := U j ∧ G a j

/- A new selector drops no unsaturated row. Once a pass finds no
   saturated row, every reported row needs exactly one witness update. -/
def misses (G : Mat R C) (y : C) (W : C → Prop) (i : R) :=
  G i y ∧ ∃ j, W j ∧ ¬G i j

theorem filterStep {U W : C → Prop} (u : sub U (G x)) (w : sub W (hits G U a))
    (s : Many 3 W) :
    (∀ i, G i y → ¬Many 3 (hits G U i) → misses G y W i) ∧
    (∀ i, misses G y W i → desc G x a i) := by
  constructor
  · intro i e n
    refine ⟨e,Classical.byContradiction fun no => n (mono ?_ s)⟩
    intro j p
    exact ⟨(w j p).1,Classical.byContradiction fun h => no ⟨j,p,h⟩⟩
  · rintro i ⟨_,j,t,n⟩
    exact ⟨j,u _ (w _ t).1,(w _ t).2,n⟩

/- Before a replayed insertion (x,y), the candidate columns for pair
   (r,i) are the row-r insertions in this interval, ignoring excluded
   columns. A new hit is made either on its first or its second side. -/
theorem replayStep {D : Mat R C} (K : C → Prop) (m : ¬G x y)
    (subG : ∀ i j, D i j → G i j) (r i : R) (ne : r ≠ i) (j : C) :
    hits (add G x y) (fun z => add D x y r z ∧ K z) i j ↔
      hits G (fun z => D r z ∧ K z) i j ∨
      (j = y ∧ K y ∧ ((r = x ∧ G i y) ∨ (i = x ∧ D r y))) := by
  have old : ¬D x y := fun h => m (subG _ _ h)
  simp only [hits,add]
  grind
end BiStream
