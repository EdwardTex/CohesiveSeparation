import Keyed

/- An active row needs all its members, but supports only its receivers.
   At unit demand, the nonreceivers are the exact recursive obligations. -/
namespace RootPeel
open DeltaFamily
variable {A W B : Type}

structure Table (A W : Type) where
  face : W → SetOf A
  takes : W → SetOf A
  inside : ∀ w, sub (takes w) (face w)

def rest (G : Table A W) (w : W) := fun a => G.face w a ∧ ¬G.takes w a

abbrev Op (A : Type) := SetOf A → SetOf A
def gfp (F : Op A) : SetOf A := fun a => ∃ S, sub S (F S) ∧ S a
def inc (F : Op A) := ∀ {S T}, sub S T → sub (F S) (F T)
def step (G : Table A W) (S : SetOf A) : SetOf A :=
  fun a => ∃ w, G.takes w a ∧ sub (rest G w) S

def keyed (G : Table A W) : Keyed.Graph A Unit Unit W where
  obj := fun _ => True
  asks := fun _ _ => True
  need := fun _ _ => 1
  rule := fun a _ _ w => G.takes w a
  dep := G.face

variable {G : Table A W} {F : Op A} {a : A} {S T : SetOf A}

theorem grow (G : Table A W) : inc (step G) := by
  rintro _ _ h x ⟨w,p,u⟩
  exact ⟨w,p,comp u h⟩

theorem sound (m : inc F) : sub (gfp F) (F (gfp F)) := by
  rintro x ⟨D,h,p⟩
  exact m (fun y q => ⟨D,h,q⟩) x (h x p)

theorem close (m : inc F) : sub (F (gfp F)) (gfp F) :=
  fun _ p => ⟨_,m (sound m),p⟩

theorem row (d : sub (rest G w) (gfp (step G))) :
    sub (G.face w) (gfp (step G)) := by
  intro y p
  by_cases h : G.takes w y
  · exact close (grow G) y ⟨w,h,d⟩
  exact d y ⟨p,h⟩

theorem unit (G : Table A W) : Keyed.live (keyed G) = gfp (step G) := by
  apply antisym
  · intro x p
    refine ⟨Keyed.live (keyed G),?_,p⟩
    intro y q
    obtain ⟨_,u,_⟩ := (Keyed.greatest y q).2 () trivial
    obtain ⟨w,v,d⟩ := u (0 : Fin 1)
    exact ⟨w,v,fun _ z => d _ z.1⟩
  intro x p
  refine ⟨gfp (step G),?_,p⟩
  intro y q
  obtain ⟨w,v,d⟩ := sound (grow G) y q
  exact ⟨trivial,fun _ _ => ⟨fun _ => (),fun _ => ⟨w,v,row d⟩,
    fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩⟩

-- Type pruning works with all positions, including other receivers.
theorem project {P : Op B} (label : A → B)
    (real : ∀ w a, G.takes w a → ∀ U, (∀ y, G.face w y → U (label y)) → P U (label a))
    (h : gfp (step G) a) : gfp P (label a) := by
  let U : SetOf B := fun b => ∃ y, gfp (step G) y ∧ label y = b
  refine ⟨U,?_,a,h,rfl⟩
  rintro _ ⟨y,q,rfl⟩
  obtain ⟨w,r,d⟩ := sound (grow G) y q
  exact real w y r U (fun z f => ⟨z,row d z f,rfl⟩)

def pin (F : Op A) (P : SetOf A) : Op A := fun S => union P (F S)
def add (F : Op A) (P R : SetOf A) : Op A :=
  fun S x => F S x ∨ (P x ∧ sub R S)

variable {P R : SetOf A}

theorem pinGrow (m : inc F) (P : SetOf A) : inc (pin F P) :=
  fun h _ y => y.imp id (m h _)

theorem addGrow (m : inc F) (P R : SetOf A) : inc (add F P R) :=
  fun h _ y => y.imp (m h _) (fun u => ⟨u.1,comp u.2 h⟩)

theorem pinned (m : inc F) (h : sub R (gfp (pin F P))) :
    gfp (add F P R) = gfp (pin F P) := by
  apply antisym
  · rintro _ ⟨D,u,v⟩
    exact ⟨D,fun y q => (u y q).elim Or.inr (fun r => Or.inl r.1),v⟩
  intro x p
  exact ⟨_,fun y q => (sound (pinGrow m P) y q).elim
    (fun r => Or.inr ⟨r,h⟩) Or.inl,p⟩

theorem unchanged (h : ¬sub R (gfp (pin F P))) : gfp (add F P R) = gfp F := by
  apply antisym
  · rintro _ ⟨D,u,v⟩
    have le : sub D (gfp (pin F P)) :=
      fun _ p => ⟨D,fun y q => (u y q).elim Or.inr (fun r => Or.inl r.1),p⟩
    exact ⟨D,fun y q => (u y q).resolve_right (fun r => h (comp r.2 le)),v⟩
  rintro _ ⟨D,u,v⟩
  exact ⟨D,fun y q => .inl (u y q),v⟩

-- If a fresh record is not a receiver, no old bit can change.
theorem silent (m : inc F) (old : ∀ S, ¬ F S a) (n : ¬P a) (r : R a) :
    gfp (add F P R) = gfp F := by
  apply unchanged
  intro h
  exact (sound (pinGrow m P) a (h a r)).elim n (old _)

theorem first (m : inc F) (ta : ¬ T a) (discard : ∀ S, sub (F S) (F (drop S a)))
    (outside : ∀ x, P x → ¬T x → x = a)
    :
    (∃ x, T x ∧ gfp (add F P R) x ∧ ¬gfp F x) ↔
      (∃ x, T x ∧ P x ∧ ¬gfp F x) ∧ sub R (gfp (pin F P)) := by
  constructor
  · rintro ⟨x,t,p,n⟩
    have good : sub R (gfp (pin F P)) := by
      by_cases h : sub R (gfp (pin F P))
      · exact h
      rw [unchanged h] at p
      exact absurd p n
    refine ⟨?_,good⟩
    apply Classical.byContradiction
    intro no
    let D := gfp (add F P R)
    have aux : ∀ y, D y → y ≠ a → F D y := by
      intro y v ne
      rcases sound (addGrow m P R) y v with q|⟨q,_⟩
      · exact q
      have ty : T y := Classical.byContradiction (fun k => ne (outside _ q k))
      have l : gfp F y := Classical.byContradiction (fun k => no ⟨y,ty,q,k⟩)
      have le : sub (gfp F) D := fun _ z => ⟨_,fun j u => Or.inl (sound m j u),z⟩
      exact m le y (sound m y l)
    -- Old clauses cannot refer to the new object. This part uses the
    -- old input's invariance under dropping the fresh coordinate.
    exact n ⟨drop D a,fun y u => discard D y (aux y u.1 u.2),p,fun e => ta (e ▸ t)⟩
  rintro ⟨⟨x,t,u,n⟩,h⟩
  rw [pinned m h]
  exact ⟨x,t,close (pinGrow m P) x (.inl u),n⟩

end RootPeel
