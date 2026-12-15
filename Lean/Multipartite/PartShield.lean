import PartBudget

/- Certificates for attaching blocks along an existing face. Private
   vertices have no neighbors across the interface at this stage. -/
namespace PartShield
open Part SilentCore Cone TriangleBlock
variable {V I : Type} {c : V → I} {G R : Dig V} {S B U : V → Prop}
  {j : I} {t : I → Nat} {x y : V} {n : Nat}

/-- A full block supplies all the edges of its supported profiles. -/
theorem supply (complete : ∀ a b, B a → B b → c a ≠ c b → G a b)
    (cap : ∀ i, Many (t i) (fun z => B z ∧ c z = i))
    (p : B x) (q : B y) (ne : c x ≠ c y) : truss c G t x y := by
  let D := fun a b => B a ∧ B b ∧ c a ≠ c b
  refine ⟨D,⟨p,q,ne⟩,fun _ _ g => ⟨g.2.1,g.1,Ne.symm g.2.2⟩,
    fun _ _ g => complete _ _ g.1 g.2.1 g.2.2,?_⟩
  intro a b e i u v
  exact BlockTools.mono (fun _ z =>
    ⟨⟨e.1,z.1,fun f => u (f.trans z.2)⟩,⟨e.2.1,z.1,fun f => v (f.trans z.2)⟩,z.2⟩) (cap i)

/-- If color j overflows, every other private color fails immediately.
    To kill the remaining private vertices, one more color not used by
    the shared face suffices. -/
theorem exclude (pos : Positive t) (g : Good c G t S)
    (bound : ∀ a, U a → ¬Many (t j) (fun z => G a z ∧ c z = j))
    (escape : ∃ i, j ≠ i ∧ ∀ a z, U a → G a z → c z = i → U z)
    (p : U x) : ¬S x := by
  have force (a) (b : U a) (u : S a) : c a = j := by
    apply Classical.byContradiction
    intro m
    exact bound a b (BlockTools.mono (fun _ z => z.2) (g a u j m))
  intro u
  obtain ⟨i,m,l⟩ := escape
  obtain ⟨z,w,v,e⟩ := Part.get (pos i) (g _ u i (fun a => m ((force _ p u).symm.trans a)))
  exact m ((force _ (l _ _ p v e) w).symm.trans e)

theorem privateDead (parts : ThreeParts I) (pos : Positive t)
    (g : OK c G R t)
    (bound : ∀ a, U a → ¬Many (t j) (fun z => G a z ∧ c z = j))
    (escape : ∃ i, j ≠ i ∧ ∀ a z, U a → G a z → c z = i → U z)
    (p : U x) : ¬R x y :=
  fun q => exclude pos (asCore parts pos g) bound escape p ⟨y,q⟩

theorem missing (pos : Positive t) (g : Good c G t S)
    (none : ∀ a z, U a → G a z → c z ≠ j)
    (diff : ∀ a, U a → c a ≠ j) (p : U x) : ¬S x := by
  intro v
  obtain ⟨z,_,e,m⟩ := Part.get (pos j) (g _ v _ (diff x p))
  exact none _ _ p e m

/-- A family of triangles closed under following one supported edge
    can be tested in isolation, even if its vertices are shared. -/
theorem localize {D : Dig V} (ok : OK c G R t) (s : Sym D)
    (closed : ∀ a b z, D a b → R a b → R a z → R b z → D a z ∧ D b z) :
    OK c D (fun a b => R a b ∧ D a b) t := by
  refine ⟨fun _ _ g => ⟨ok.1 _ _ g.1,s _ _ g.2⟩,fun _ _ g => g.2,?_⟩
  intro a b m i u v
  apply BlockTools.mono _ (ok.2.2 _ _ m.1 i u v)
  rintro z ⟨l,r,w⟩
  have e := closed _ _ _ m.2 m.1 l r
  exact ⟨⟨l,e.1⟩,⟨r,e.2⟩,w⟩

theorem noRegion {D : Dig V} (parts : ThreeParts I) (pos : Positive t)
    (ok : OK c G R t) (s : Sym D)
    (closed : ∀ a b z, D a b → R a b → R a z → R b z → D a z ∧ D b z)
    (scarce : ¬Many (t j) (fun z => (∃ a, D z a) ∧ c z = j))
    (p : D x y) : ¬R x y := by
  intro m
  let H := fun a b => R a b ∧ D a b
  have o : OK c D H t := localize ok s closed
  have g := asCore parts pos o
  obtain ⟨i,ne,_⟩ := parts j j
  have q : ∃ a, (∃ b, H a b) ∧ c a ≠ j := by
    by_cases e : c x = j
    · obtain ⟨a,r,_,l⟩ := Part.get (pos i)
        (g x ⟨y,m,p⟩ i (fun z => ne (e.symm.trans z)))
      exact ⟨a,r,fun f => ne (f.symm.trans l)⟩
    exact ⟨x,⟨y,m,p⟩,e⟩
  obtain ⟨a,b,h⟩ := q
  apply scarce
  apply BlockTools.mono _ (g a b j h)
  rintro z ⟨⟨w,_,l⟩,_,v⟩
  exact ⟨⟨w,l⟩,v⟩

/-- Every positive core uses every color. A bounded color different
    from j gives a uniform upper bound on its j coordinate. -/
theorem ceiling (pos : Positive t) (g : Good c G t S) (m : S x)
    (w : ∃ i, i ≠ j ∧ ∀ a, c a = i → ¬Many (n+1) (fun z => G a z ∧ c z = j)) :
    t j ≤ n := by
  obtain ⟨i,ne,u⟩ := w
  have q : ∃ a, S a ∧ c a = i := by
    by_cases b : c x = i
    · exact ⟨x,m,b⟩
    obtain ⟨a,v,_,e⟩ := Part.get (pos i) (g _ m i b)
    exact ⟨a,v,e⟩
  obtain ⟨a,v,e⟩ := q
  apply Nat.le_of_not_lt
  intro f
  exact u a e (BlockTools.weaken f (BlockTools.mono (fun _ z => z.2)
    (g _ v j (fun b => ne (e.symm.trans b)))))

/-- After attaching triangle-free private blocks along single vertices,
    the full positive Core table is a box independent of the old graph. -/
theorem coreBox (pos : Positive t)
    (floor : ∀ a i, c a ≠ i → Many n (fun z => G a z ∧ c z = i))
    (high : ∀ i, n < t i → ∀ a, core c G t a → B a)
    (cap : ∀ j, ∃ i, i ≠ j ∧ ∀ a, c a = i →
      ¬Many (n+1) (fun z => B z ∧ G a z ∧ c z = j)) :
    core c G t x ↔ ∀ j, t j ≤ n := by
  constructor
  · intro m j
    apply Nat.le_of_not_lt
    intro f
    obtain ⟨i,ne,u⟩ := cap j
    have q : ∃ a, core c G t a ∧ c a = i := by
      by_cases e : c x = i
      · exact ⟨x,m,e⟩
      obtain ⟨a,v,_,l⟩ := Part.get (pos i) (greatest _ m i e)
      exact ⟨a,v,l⟩
    obtain ⟨a,v,e⟩ := q
    exact u a e (BlockTools.weaken f (BlockTools.mono
      (fun _ z => ⟨high _ f _ z.1,z.2⟩)
      (greatest _ v j (fun b => ne (e.symm.trans b)))))
  intro w
  exact ⟨fun _ => True,trivial,fun a _ i b => BlockTools.weaken (w i)
    (BlockTools.mono (fun _ z => ⟨trivial,z⟩) (floor a i b))⟩

end PartShield
