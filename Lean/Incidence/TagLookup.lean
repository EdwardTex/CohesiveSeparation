import TagTwin

namespace TagLookup
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys TagTwin
open Mass (num)
variable {V I K : Type} {D : List V} {P : Family V} {X W E : SetOf V}
  {x : V} {d m : Nat} {k : I → Nat} {f : I → SetOf V → K} {i : I}
  {s : SetOf V → SetOf V}

theorem inclusion (t : survives D P d m k f X)
    {R : Family V} (v : sub P R) : survives D R d m k f X := by
  obtain ⟨S,u,b⟩ := t
  refine ⟨S,fun Y a => ⟨⟨v _ (u _ a).1.1,(u _ a).1.2⟩,?_⟩,b⟩
  intro i l
  apply BlockTools.mono _ ((u _ a).2 i l)
  rintro z ⟨W,⟨w,n,q,e⟩,p⟩
  exact ⟨W,⟨v _ w,n,q,e⟩,p⟩

theorem monotone (t : survives D (old P E) d m k f X) : survives D P d m k f X :=
  inclusion t (fun _ a => a.1)

theorem witness (pos : ∃ j, 0 < k j) (t : survives D P d m k f X) :
    ∃ W, active D P d m k f W ∧ sub X W := by
  obtain ⟨j,e⟩ := pos
  obtain ⟨_,v,_⟩ := extensions t j
  obtain ⟨W,w,l,_⟩ := v ⟨0,e⟩
  exact ⟨_,w,l⟩

theorem swap (gr : Ground D) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (a : Substitute D P m f x i s) (t : survives D P d m k f X) :
    survives D P d m k f (s X) := by
  obtain ⟨W,w,l⟩ := witness pos t
  exact (activeFlip gr h a w).2.2 _ ((a.size gr X).trans (Keyed.greatest _ t).1.2) (a.mono l)

/-- One substitute, chosen once, can read every object containing x.
    Even objects absent before the insertion may be queried. -/
theorem through (gr : Ground D) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (u : E x) (q : X x) :
    survives D P d m k f X ↔ survives D (old P E) d m k f (s X) := by
  constructor
  · intro v
    obtain ⟨W,w,l⟩ := witness pos v
    have n := (a.replace W w.1 w.2.1 (l x q)).1
    exact frozen gr h c u (fun t => n (a.mono l _ t)) (swap gr h pos a v)
  intro v
  have y := swap gr h pos a (monotone v)
  rwa [a.inv] at y

theorem lookup (gr : Ground D) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (u : E x) (X : SetOf V) :
    survives D P d m k f X ↔
      (¬X x ∧ survives D (old P E) d m k f X) ∨ (X x ∧ survives D (old P E) d m k f (s X)) := by
  by_cases b : X x
  · simp only [b,not_true_eq_false,false_and,false_or,true_and]
    exact through gr h pos c a u b
  simp only [b,not_false_eq_true,true_and,false_and,or_false]
  exact ⟨frozen gr h c u b,monotone⟩

theorem flag (gr : Ground D) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (u : E x) :
    gain D P E d m k f ↔
      ∃ X, old P E X ∧ num D X=d ∧ X x ∧ survives D (old P E) d m k f (s X) ∧
        ¬survives D (old P E) d m k f X := by
  constructor
  · rintro ⟨X,t,n,v,b⟩
    have q := localize gr h v b x ⟨u,c⟩
    exact ⟨X,t,n,q,(through gr h pos c a u q).mp v,b⟩
  rintro ⟨X,t,n,q,v,b⟩
  exact ⟨X,t,n,(through gr h pos c a u q).mpr v,b⟩
end TagLookup
