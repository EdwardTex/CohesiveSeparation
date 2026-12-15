import ColorSelect

namespace ColorLayer
open DeltaFamily ColorCount Mass
open scoped Classical
variable {V I J : Type} {P : Family V} {E X Y W : SetOf V}
  {M : Model V I J} {L : List (SetOf V)} {j : J}

/-- Carry the intersection with X ∪ Y by a single injection.
    All vertices outside that set remain where they were. -/
theorem relabel (d : FaceCount.Ground M.D) (m : obj M X) (n : obj M Y) :
    ∃ f : SetOf V → SetOf V,
      (∀ W, sub X W → sub Y (f W) ∧ sub (f W) (DeltaFamily.union W Y) ∧
        ∀ i, size M.D M.c (f W) i = size M.D M.c W i) ∧
      ∀ W U, sub X W → sub X U → f W = f U → W = U := by
  let H := DeltaFamily.union X Y
  have x : sub X H := fun _ p => .inl p
  have y : sub Y H := fun _ p => .inr p
  have cap : le M.D M.c (FaceCount.rest H X) (FaceCount.rest H Y) := by
    intro i
    have k := ColorCount.split M.D M.c x i
    have l := ColorCount.split M.D M.c y i
    rw [m i] at k
    rw [n i] at l
    omega
  obtain ⟨g,a,b⟩ := ColorCount.embed d cap
  let A (W : SetOf V) := fun z => W z ∧ H z
  let B (W : SetOf V) := FaceCount.rest (A W) X
  have r (W) : sub (B W) (FaceCount.rest H X) := fun _ p => ⟨p.1.2,p.2⟩
  let C (W) := DeltaFamily.union Y (g (B W))
  have h (W) : sub (C W) H := fun _ p =>
    p.elim (y _) (fun t => ((a _ (r W)).1 _ t).1)
  have z (W) : FaceCount.rest (C W) Y = g (B W) :=
    antisym (fun _ p => p.1.resolve_left p.2)
      (fun _ p => ⟨.inr p,((a _ (r W)).1 _ p).2⟩)
  let f (W) := DeltaFamily.union (C W) (FaceCount.rest W H)
  have inside (W) : sub (C W) (f W) := fun _ p => .inl p
  have out (W) : FaceCount.rest (f W) (C W) = FaceCount.rest W H :=
    antisym (fun _ p => p.1.resolve_left p.2) (fun _ p => ⟨.inr p,fun t => p.2 (h W _ t)⟩)
  have orig (W) : FaceCount.rest W (A W) = FaceCount.rest W H :=
    antisym (fun _ p => ⟨p.1,fun t => p.2 ⟨p.1,t⟩⟩) (fun _ p => ⟨p.1,fun t => p.2 t.2⟩)
  refine ⟨f,?_,?_⟩
  · intro W i
    refine ⟨fun _ p => .inl (.inl p),?_,?_⟩
    · rintro v (p|p)
      · exact (h W _ p).imp_left (i _)
      exact .inl p.1
    intro t
    have k : sub (A W) W := fun _ p => p.1
    have l : sub X (A W) := fun _ p => ⟨i _ p,x _ p⟩
    have u : sub Y (C W) := fun _ p => .inl p
    rw [ColorCount.split M.D M.c (inside W),out W,ColorCount.split M.D M.c k,orig W,
      ColorCount.split M.D M.c l,ColorCount.split M.D M.c u,z W,(a _ (r W)).2,n t,m t]
  intro W U i l e
  have back (W) : (fun v => f W v ∧ H v) = C W :=
    antisym (fun _ p => p.1.resolve_right (fun o => o.2 p.2))
      (fun _ p => ⟨.inl p,h W _ p⟩)
  have eq : C W = C U := by rw [←back W,←back U,e]
  have s : B W = B U := b _ _ (r W) (r U) (by rw [←z W,←z U,eq])
  have t : FaceCount.rest W H = FaceCount.rest U H := by rw [←out W,←out U,e,eq]
  funext v
  by_cases p : X v
  · exact propext (iff_of_true (i _ p) (l _ p))
  by_cases u : H v
  · simpa [B,FaceCount.rest,A,p,u] using congrFun s v
  simpa [FaceCount.rest,u] using congrFun t v

/-- The union of the downward closures of all born facets. -/
def star (P : Family V) (E : SetOf V) : Family V :=
  fun W => ∃ F, birth P E F ∧ sub W F

def shadow (M : Model V I J) (P : Family V) (E : SetOf V) : Family V :=
  fun Y => obj M Y ∧ ∃ X, sub E X ∧ live M P X ∧ sub (blue M E Y) X ∧
    ∀ F, birth P E F → sub (red M E X) F → sub (red M E Y) F

theorem shadowGood (a : Local M P E L) : good M (star P E) (shadow M P E) := by
  rintro Y ⟨n,X,e,l,h,g⟩
  obtain ⟨p,m,t⟩ := greatest _ l
  have extend {F} (b : birth P E F) (u : sub X F) : sub Y F := by
    intro z r
    by_cases v : touched M.c E (M.c z)
    · exact g F b (fun _ q => u _ q.1) z ⟨r,v⟩
    exact u z (h z ⟨r,v⟩)
  refine ⟨?_,n,?_⟩
  · obtain ⟨b,i⟩ := NetDelta.complete a.h a.d.all p
    have r := birthIff.mpr ⟨b,comp e i⟩
    exact ⟨_,r,extend r i⟩
  obtain ⟨f,k,r⟩ := relabel a.d m n
  intro j
  obtain ⟨w,q,i⟩ := t j
  refine ⟨fun z => f (w z),?_,fun z v b => i z v (r _ _ (q z).1 (q v).1 b)⟩
  intro z
  obtain ⟨x,b,u,v⟩ := q z
  obtain ⟨y,o,c⟩ := k (w z) x
  refine ⟨y,?_,fun j => (c j).trans (u j),?_⟩
  · obtain ⟨d,l⟩ := NetDelta.complete a.h a.d.all b
    have s := birthIff.mpr ⟨d,comp e (comp x l)⟩
    exact ⟨_,s,fun _ p => (o _ p).elim (l _) (extend s (comp x l) _)⟩
  intro T d j
  have u' : sub (blue M E T) (w z) :=
    fun _ p => (o _ (j _ p.1)).elim id (fun r => x _ (h _ ⟨r,p.2⟩))
  obtain ⟨U,a₁,a₂,a₃,a₄,a₅⟩ := selectRed a b u (comp e x) d u'
  refine ⟨d,U,a₁,v U a₃ a₂,a₄,?_⟩
  intro F s l z p
  have wr := a₅ F s l
  rcases o z (j z p.1) with w'|y'
  · exact wr z ⟨w',p.2⟩
  exact g F s (fun _ q => wr _ ⟨x _ q.1,q.2⟩) z ⟨y',p.2⟩

theorem starLift (h : hereditary P) (l : live M (star P E) X) : live M P X := by
  have t : ∀ Y, star P E Y → P Y := by
    rintro Y ⟨F,b,i⟩
    exact h _ _ i b.1.1
  obtain ⟨S,m,p⟩ := l
  exact ⟨S,fun Y u => ⟨t _ (m Y u).1,(m Y u).2.1,
    mapEnough (m Y u).2.2 t (fun _ => id)⟩,p⟩

theorem starFresh (a : Local M P E L) (e : sub E X) :
    live M P X ↔ live M (star P E) X :=
  ⟨fun l => ⟨_,shadowGood a,(greatest _ l).2.1,X,e,l,fun _ p => p.1,fun _ _ u => u⟩,
    starLift a.h⟩

theorem starDirect (a : Local M P E L) (b : active M P (live M P) j W)
    (e : sub E W) (n : obj M X) (x : sub X W) : live M (star P E) X := by
  obtain ⟨Y,i,t,r,l,k⟩ := selectRed a b.1 b.2.1 e n (fun _ p => x _ p.1)
  exact ⟨_,shadowGood a,n,Y,i,b.2.2 Y r t,l,fun F m u z p => k F m u z ⟨x _ p.1,p.2⟩⟩

theorem starReduce (a : Local M P E L) (x : old P E X) :
    live M P X ↔ retain M P E (live M (star P E)) X :=
  recompute a.h (fun _ => starLift a.h) (fun _ _ _ => starDirect a) x

theorem starFlag (a : Local M P E L) :
    (∃ X, old P E X ∧ live M P X ∧ ¬live M (old P E) X) ↔
    ∃ X, old P E X ∧ live M (star P E) X ∧ ¬live M (old P E) X :=
  detect a.h (fun _ => starLift a.h) (fun _ _ _ => starDirect a)

end ColorLayer
