import PathPeel

namespace PathGain
open DeltaFamily FaceCount FaceSlice FaceMass FrozenSpectrum PathPeel
open Mass (num)
variable {V I : Type} {D : List V} {Ω : List (SetOf V)}
  {P : Family V} {d H i : Nat} {X A B : SetOf V} {k : I → Nat}

-- A depth maximum plus the repeated strict ancestors fit into one d-face.
theorem tipKey (g : Ground D) {z : V} {depth : SetOf V → Nat} {M W : SetOf V}
    (p : W z) (last : ∀ Y, Y z → sub Y W → depth Y = depth W)
    (few : num D (drop (marks M W) z) < d) :
    ∃ B, sub B W ∧ num D B ≤ d ∧ sub (marks M W) B ∧
      ∀ Y, sub B Y → sub Y W → depth Y = depth W := by
  refine ⟨put (drop (marks M W) z) z,fun _ h =>
    h.elim (fun a => a.1.1) (fun e => e.symm ▸ p),?_,?_,fun Y j => last Y (j z (.inr rfl))⟩
  · rw [plus g _ (fun h => h.2 rfl)]
    exact few
  · intro y h
    by_cases e : y=z
    · exact .inr e
    exact .inl ⟨h,e⟩

-- Every transversal admits replacements at strictly more than d positions.
def choices (P : Family V) (D : List V) (H d : Nat) :=
  ∀ X, obj P D d X →
    ∃ A B, P A ∧ sub X A ∧ num D A = H ∧ d < num D B ∧
      ∀ z, B z → ∃ A' y, P A' ∧ sub (drop A z) A' ∧ num D A' = H ∧ A' y ∧ ¬A y

theorem pair (c : choices P D H d) (x : obj P D d X) :
    ∃ A A' y, P A ∧ P A' ∧ sub X A ∧ sub X A' ∧ num D A = H ∧ num D A' = H ∧
      A' y ∧ ¬A y := by
  obtain ⟨A,B,a,t,n,b,r⟩ := c X x
  obtain ⟨z,z1,z2⟩ := gap (A:=X) (B:=B) (D:=D) (by rw [x.2]; exact b)
  obtain ⟨A',y,p,l,h,u,v⟩ := r z z1
  exact ⟨A,A',y,a,p,t,fun i m => l _ ⟨t i m,fun e => z2 (e ▸ m)⟩,n,h,u,v⟩

theorem extra (g : Ground D) (o : Ground Ω) (her : hereditary P)
    (c : choices P D H d) (x : obj P D d X) (lo : 0 < i) (hi : i ≤ H-d) :
    bin (H-d) i < num Ω (ext P D d (obj P D d) X i) := by
  obtain ⟨A,A',y,p,q,t,u,n,n',a,b⟩ := pair c x
  have sz : num D (rest A X) = H-d := by
    have := splitSize D t
    rw [n,x.2] at this
    omega
  have sz' : num D (rest A' X) = H-d := by
    have := splitSize D u
    rw [n',x.2] at this
    omega
  have sy : sub (put (FaceBlocks.nil _) y) (rest A' X) := by
    rintro z (h|rfl)
    · exact False.elim h
    exact ⟨a,fun h => b (t _ h)⟩
  obtain ⟨E,m,e,l⟩ := fill g sy (r:=i)
    (by rw [plus g _ (by exact fun h => h),FaceBlocks.zero]; exact lo) (by rwa [sz'])
  have e1 := inside her q u x.2 E (i:=i) ⟨e,l⟩
  have e2 : ¬layer D (rest A X) i E := fun z => b (z.1 y (m y (.inr rfl))).1
  rw [← sz,← cells g o]
  exact Mass.strict (o.all E) e1 e2 (fun T _ r => inside her p t x.2 T r)

theorem higher (g : Ground D) (o : Ground Ω) (her : hereditary P)
    (c : choices P D H d) (x : obj P D d X)
    (range : ∀ j, 0 < k j ∧ k j ≤ H-d) {test : Profile I → Prop}
    (up : increasing test) (yes : test (fun j => cap H d k j + 1)) :
    live (system P D Ω d k) test X :=
  lower up (S:=obj P D d) x (fun _ h => ⟨h,fun j =>
    extra g o her c h (range j).1 (range j).2⟩) yes

end PathGain
