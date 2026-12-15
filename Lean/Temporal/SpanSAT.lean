import SpanDelta
import LossSAT

/- At time zero clause vertices can join the edited pair. At time one
   they cannot. A dummy clause and shield block both vertex faces. -/
namespace SpanSAT
open DeltaFamily LossSAT Point SpanDelta
variable {I C : Type}
abbrev Node (I C : Type) := Point I (Option C)
def padded (F : Formula I C) : Formula I (Option C)
  | none => fun _ _ => False
  | some j => F j

def early (F : Formula I C) (a b : Node I C) :=
  ok (padded F) a b ∨ ∃ j, (a = y ∧ b = clause (some j)) ∨ (b = y ∧ a = clause (some j))

def zero (F : Formula I C) : Family (Node I C) :=
  fun S => ∀ a, S a → ∀ b, S b → early F a b
def post (F : Formula I C) : Trace (Node I C) :=
  fun S t => t ≤ 1 ∧ zero F S ∧ (t = 1 → valid (padded F) S)
def both : Span := fun t => t ≤ 1
def left : Span := fun t => t = 0
def gap : Span := fun t => t = 1

variable {F : Formula I C} {f : I → Bool} {S : SetOf (Node I C)} {J : Span}
theorem weaker (h : valid (padded F) S) : zero F S :=
  fun _ m _ n => .inl (h _ m _ n)
theorem her (F : Formula I C) : SpanDelta.her (post F) := by
  intro A B s t p
  exact ⟨p.1,fun a m b n => p.2.1 _ (s _ m) _ (s _ n),
    fun e => LossSAT.her _ A B s (p.2.2 e)⟩

theorem unblocked :
    maximal (zero F) (sheet f) ↔ Sat F f := by
  constructor
  · intro m c
    apply Classical.byContradiction
    intro no
    have a : ∀ b, sheet (C:=Option C) f b → early F (clause (some c)) b := by
      rintro (_|_|_|⟨i,v⟩|d) b
      · exact .inl trivial
      · exact .inr ⟨c,.inr ⟨rfl,rfl⟩⟩
      · exact False.elim b
      · exact .inl (fun r => no ⟨i,by rw [←show v = f i from b]; exact r⟩)
      · exact False.elim b
    have q : zero F (put (sheet f) (clause (some c))) := by
      rintro u (h|rfl) v (t|rfl)
      · exact m.1 _ h _ t
      · rcases a u h with p|⟨j,p|p⟩
        · exact .inl (sym _ _ _ p)
        · exact .inr ⟨j,.inr p⟩
        · exact .inr ⟨j,.inl p⟩
      · exact a _ t
      · exact .inl (loop _ _)
    exact m.2 _ q (fun _ r => .inl r) _ (.inr rfl)
  · intro h
    refine ⟨weaker (feasible _ _),?_⟩
    intro T q s
    rintro (_|_|_|⟨i,b⟩|(_|c)) m
    · trivial
    · trivial
    · have := q x (s _ trivial) _ m
      simp [early,ok] at this
    · have := q _ m (lit i (f i)) (s _ rfl)
      simpa [early,ok,sheet] using this
    · have := q y (s _ trivial) _ m
      simp [early,ok] at this
    · obtain ⟨i,t⟩ := h c
      have d := q _ m (lit i (f i)) (s _ rfl)
      simp [early,ok,padded,t] at d

theorem full : interval both :=
  ⟨⟨0,Nat.zero_le _⟩,fun _ _ _ b _ _ h => Nat.le_trans h b⟩
theorem births :
    born (post F) ends gap S J ↔ J = both ∧ ∃ f, S = sheet f := by
  rw [SpanDelta.birth]
  constructor
  · rintro ⟨m,v,t,rfl,h⟩
    have a := (m.1.1 _ h).2.2 rfl
    have q : maximal (valid (padded F)) S := ⟨a,fun T u =>
      m.1.2 _ (fun i w => ⟨(m.1.1 i w).1,weaker u,fun _ => u⟩)⟩
    exact ⟨antisym (fun i w => (m.1.1 i w).1)
      (m.2.2.2 _ full (fun _ u => ⟨u,weaker a,fun _ => a⟩) (fun i w => (m.1.1 i w).1)),
      LossSAT.births.mp (birthIff.mpr ⟨q,v⟩)⟩
  · rintro ⟨rfl,f,rfl⟩
    have m := (birthIff.mp ((LossSAT.births (F:=padded F)).mpr ⟨f,rfl⟩)).1
    have p : allAt (post F) both (sheet f) := fun i u => ⟨u,weaker m.1,fun _ => m.1⟩
    exact ⟨⟨⟨p,fun T h => m.2 _ ((h 1 (Nat.le_refl _)).2.2 rfl)⟩,
      full,p,fun _ _ h _ t q => (h t q).1⟩,endpoints _,1,rfl,Nat.le_refl _⟩

theorem timeFace :
    top (pre (post F) ends gap) (sheet f) left ↔ Sat F f := by
  rw [←unblocked]
  constructor
  · intro m
    refine ⟨(m.1.1 0 rfl).1.2.1,?_⟩
    intro T h
    apply m.1.2
    rintro t rfl
    exact ⟨⟨by decide,h,by simp⟩,fun q => (by decide : 0 ≠ 1) q.2⟩
  · intro m
    have p : allAt (pre (post F) ends gap) left (sheet f) := by
      rintro t rfl
      exact ⟨⟨by decide,m.1,by simp⟩,fun q => (by decide : 0 ≠ 1) q.2⟩
    refine ⟨⟨p,fun T h => m.2 _ (h 0 rfl).1.2.1⟩,⟨⟨0,rfl⟩,?_⟩,p,?_⟩
    · unfold left; intros; omega
    · intro J _ h _ t u
      have n : t ≠ 1 := fun q => (h t u).2 ⟨endpoints _,q⟩
      have := (h t u).1.1
      unfold left; omega

theorem oldFull : allAt (pre (post F) ends gap) both = old (valid (padded F)) ends := by
  funext T
  apply propext
  constructor
  · intro a
    have t := a 1 (Nat.le_refl _)
    exact ⟨t.1.2.2 rfl,fun h => t.2 ⟨h,rfl⟩⟩
  · exact fun h _ u => ⟨⟨u,weaker h.1,fun _ => h.1⟩,fun v => h.2 v.1⟩

theorem losses :
    lost (post F) ends gap S J ↔ J = left ∧ ∃ f, Sat F f ∧ S = sheet f := by
  rw [SpanDelta.losses (her F)]
  constructor
  · rintro ⟨m,T,K,b,r⟩
    obtain ⟨rfl,f,rfl⟩ := births.mp b
    rcases r with ⟨rfl,a,e,rfl⟩|⟨rfl,v⟩
    · have q := m.1
      rw [oldFull] at q
      rcases e with rfl|rfl
      · exact (ySide _ _ q).elim
      · obtain ⟨i,t⟩ := xSide.mp q none
        exact False.elim t
    · have u : sub J left := by
        intro i p
        have d := v.2.1 i p
        unfold both gap at d
        unfold left; omega
      have eq := antisym u (v.2.2 left
        ⟨⟨0,rfl⟩,by unfold left; intros; omega⟩
        (by rintro i rfl; exact ⟨Nat.zero_le _,by unfold gap; decide⟩) u)
      subst J
      exact ⟨rfl,f,timeFace.mp m,rfl⟩
  · rintro ⟨rfl,f,s,rfl⟩
    refine ⟨timeFace.mpr s,_,_,births.mpr ⟨rfl,f,rfl⟩,.inr ⟨rfl,?_⟩⟩
    refine ⟨⟨⟨0,rfl⟩,by unfold left; intros; omega⟩,?_,?_⟩
    · rintro t rfl; exact ⟨Nat.zero_le _,by unfold gap; decide⟩
    · intro K _ h _ t q
      have d := h t q
      unfold both gap at d
      unfold left; omega
end SpanSAT
