import FaceBarrier

namespace ColorCount
open FaceCount DeltaFamily Mass Cone
variable {V I : Type} {D : List V} {c : V → I}
  {A B X Y : SetOf V} {r s : I → Nat} {k : Nat}

def part (c : V → I) (A : SetOf V) (i : I) : SetOf V :=
  fun x => A x ∧ c x = i

noncomputable def size (D : List V) (c : V → I) (A : SetOf V) (i : I) :=
  num D (part c A i)

def shape (D : List V) (c : V → I) (A : SetOf V) (r : I → Nat) :=
  ∀ i, size D c A i = r i

def le (D : List V) (c : V → I) (A B : SetOf V) :=
  ∀ i, size D c A i ≤ size D c B i

theorem restrict (h : sub A B) (c : V → I) (i : I) :
    sub (part c A i) (part c B i) := fun _ q => ⟨h _ q.1,q.2⟩

theorem less (h : sub A B) : le D c A B :=
  fun i => Mass.mono D (fun _ _ => restrict h c i _)

theorem pieces (g : I → SetOf V) (h : ∀ i x, g i x → c x = i) (i : I) :
    part c (fun x => g (c x) x) i = g i := by
  apply antisym
  · rintro x ⟨q,e⟩
    exact e ▸ q
  · intro x q
    have e := h i x q
    exact ⟨by change g (c x) x; rw [e]; exact q,e⟩

theorem complete (d : Ground D) (h : sub A B) (lo : ∀ i, size D c A i ≤ r i)
    (hi : ∀ i, r i ≤ size D c B i) :
    ∃ X, sub A X ∧ sub X B ∧ shape D c X r := by
  have e := fun i => FaceCount.fill d (restrict h c i) (lo i) (hi i)
  let g := fun i => Classical.choose (e i)
  have u : ∀ i, sub (part c A i) (g i) ∧ sub (g i) (part c B i) ∧ num D (g i) = r i :=
    fun i => Classical.choose_spec (e i)
  refine ⟨fun x => g (c x) x,fun x p => (u _).1 x ⟨p,rfl⟩,
    fun x p => ((u (c x)).2.1 x p).1,?_⟩
  intro i
  unfold size
  rw [pieces g (fun j x p => ((u j).2.1 x p).2)]
  exact (u i).2.2

theorem split (D : List V) (c : V → I) (h : sub X A) (i : I) :
    size D c A i = size D c X i + size D c (rest A X) i := by
  have e : rest (part c A i) (part c X i) = part c (rest A X) i := by
    apply antisym
    · exact fun _ q => ⟨⟨q.1.1,fun p => q.2 ⟨p,q.1.2⟩⟩,q.1.2⟩
    · exact fun _ q => ⟨⟨q.1.1,q.2⟩,fun p => q.1.2 p.1⟩
  unfold size
  rw [splitSize D (restrict h c i),e]

/-- An injection of the entire face family preserving all type counts at once. -/
theorem embed (d : Ground D) (u : le D c A B) :
    ∃ f : SetOf V → SetOf V,
      (∀ S, sub S A → sub (f S) B ∧ ∀ i, size D c (f S) i = size D c S i) ∧
      ∀ S T, sub S A → sub T A → f S = f T → S = T := by
  have e := fun i => FaceCount.embed d (u i)
  let g := fun i => Classical.choose (e i)
  have t := fun i => Classical.choose_spec (e i)
  let f := fun (S : SetOf V) x => g (c x) (part c S (c x)) x
  have a {S} (h : sub S A) (i : I) : part c (f S) i = g i (part c S i) :=
    pieces (fun j => g j (part c S j))
      (fun j x p => ((t j).1 _ (restrict h c j)).1 x p |>.2) i
  refine ⟨f,?_,?_⟩
  · intro S h
    refine ⟨fun x p => (((t (c x)).1 _ (restrict h c _)).1 x p).1,?_⟩
    intro i
    unfold size
    rw [a h i]
    exact ((t i).1 _ (restrict h c i)).2
  · intro S T h l q
    have z (i : I) : part c S i = part c T i := by
      apply (t i).2 _ _ (restrict h c i) (restrict l c i)
      change g i _ = g i _
      rw [←a h,←a l,q]
    funext x
    simpa [part] using congrFun (z (c x)) x

def room (D : List V) (c : V → I) (s : I → Nat) (k : Nat) (A X : SetOf V) :=
  Many k (fun W => sub X W ∧ sub W A ∧ shape D c W s)

theorem transport (d : Ground D) (x : sub X A) (y : sub Y B)
    (m : shape D c X r) (n : shape D c Y r) (u : le D c A B)
    (h : room D c s k A X) : room D c s k B Y := by
  have cap : le D c (rest A X) (rest B Y) := by
    intro i
    have hi := u i
    rw [split D c x,split D c y,m i,n i] at hi
    omega
  obtain ⟨f,t,g⟩ := embed d cap
  have incl {W} (w : sub W A) : sub (rest W X) (rest A X) :=
    fun z p => ⟨w z p.1,p.2⟩
  have back {W} (w : sub W A) :
      rest (DeltaFamily.union Y (f (rest W X))) Y = f (rest W X) := by
    apply antisym
    · exact fun _ p => p.1.resolve_left p.2
    · exact fun _ p => ⟨.inr p,((t _ (incl w)).1 _ p).2⟩
  obtain ⟨w,p,i⟩ := h
  refine ⟨fun j => DeltaFamily.union Y (f (rest (w j) X)),?_,?_⟩
  · intro j
    obtain ⟨b,a,z⟩ := p j
    obtain ⟨v,q⟩ := t _ (incl a)
    have l : sub Y (DeltaFamily.union Y (f (rest (w j) X))) := fun _ h => .inl h
    refine ⟨l,fun e j => j.elim (y e) (fun u => (v _ u).1),?_⟩
    intro e
    rw [split D c l,back a,q,n e,←m e,←split D c b,z e]
  · intro j l e
    have a := (p j).2.1
    have b := (p l).2.1
    have v := congrArg (fun S => rest S Y) e
    dsimp only at v
    rw [back a,back b] at v
    have q := g _ _ (incl a) (incl b) v
    apply i
    funext z
    by_cases u : X z
    · exact propext (iff_of_true ((p j).1 z u) ((p l).1 z u))
    · simpa [rest,u] using congrFun q z
end ColorCount
