import TagLookup

namespace TagCount
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys TagTwin TagLookup
open Mass (num)
variable {V I K : Type} {D : List V} {P C R : Family V} {A X E : SetOf V}
  {Ω : List (SetOf V)} {x : V} {d m : Nat} {k : I → Nat} {f : I → SetOf V → K}
  {i : I} {s : SetOf V → SetOf V}

def above (C : Family V) (A : SetOf V) := fun X => C X ∧ sub A X
def promoted (D : List V) (P : Family V) (E : SetOf V) (d m : Nat) (k : I → Nat)
    (f : I → SetOf V → K) :=
  fun X => old P E X ∧ survives D P d m k f X ∧ ¬survives D (old P E) d m k f X

theorem move (o : Ground Ω) (a : Flip s) (h : ∀ X, C X → R (s X)) : num Ω C ≤ num Ω R := by
  apply (FaceMass.many o).mp
  apply mapMany (fun X Y => s X=Y) _ _ ((FaceMass.many o (P:=C)).mpr (Nat.le_refl _))
  · exact fun _ u => ⟨_,h _ u,rfl⟩
  intro X Y _ l r
  exact (a.inv X).symm.trans ((congrArg s (l.trans r.symm)).trans (a.inv Y))

theorem copy (gr : Ground D) (o : Ground Ω) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (u : E x) (b : A x) :
    num Ω (above (survives D P d m k f) A) =
    num Ω (above (survives D (old P E) d m k f) (s A)) := by
  apply Nat.le_antisymm
  · exact move o a.toFlip (fun X t => ⟨(through gr h pos c a u (t.2 _ b)).mp t.1,a.mono t.2⟩)
  apply move o a.toFlip
  intro X t
  have y := a.mono t.2
  rw [a.inv] at y
  exact ⟨swap gr h pos a (monotone t.1),y⟩

/-- Three old counters determine the exact number of promotions.
    The image of the whole edit accounts for newly feasible objects. -/
theorem exact (gr : Ground D) (o : Ground Ω) (h : hereditary P) (pos : ∃ j, 0 < k j)
    (c : covered D P m f x) (a : Substitute D P m f x i s) (u : E x) :
    let count := fun A => num Ω (above (survives D (old P E) d m k f) A)
    let point := put (FaceBlocks.nil V) x
    count (s point) = count point + count (s E) + num Ω (promoted D P E d m k f) := by
  let S := put (FaceBlocks.nil V) x
  let T := survives D P d m k f
  let R := survives D (old P E) d m k f
  have one : S x := .inr rfl
  have incl : sub (above R S) (above T S) := fun _ v => ⟨monotone v.1,v.2⟩
  have new : sub (above T E) (rest (above T S) (above R S)) := by
    intro X t
    exact ⟨⟨t.1,fun _ v => v.elim False.elim (fun e => e.symm ▸ t.2 x u)⟩,
      fun q => (Keyed.greatest _ q.1).1.1.2 t.2⟩
  have e : rest (rest (above T S) (above R S)) (above T E)=promoted D P E d m k f := by
    funext X; apply propext
    constructor
    · rintro ⟨⟨⟨t,v⟩,n⟩,b⟩
      exact ⟨⟨(Keyed.greatest _ t).1.1,fun y => b ⟨t,y⟩⟩,t,fun q => n ⟨q,v⟩⟩
    rintro ⟨t,v,n⟩
    have q := localize gr h v n x ⟨u,c⟩
    exact ⟨⟨⟨v,fun _ r => r.elim False.elim (fun e => e.symm ▸ q)⟩,
      fun y => n y.1⟩,fun r => t.2 r.2⟩
  have first := splitSize Ω incl
  have second := splitSize Ω new
  rw [e] at second
  rw [second,copy (d:=d) gr o h pos c a u one,copy (d:=d) gr o h pos c a u u,←Nat.add_assoc] at first
  exact first
end TagCount
