import PortShape

/- A one-way internal port puts all closed residual walks in one
   communicating class. A failed turn leads to an earlier contact. -/
namespace MixedReach
open PortShape
variable {A I : Type} [DecidableEq I] (R : Rule A I)

def dst (i : I) := R.src (R.rev i)

inductive Walk : A → A → Prop where
  | nil (a) : Walk a a
  | snoc {a i} : Walk a (R.src i) → 0 < R.k i → Walk a (dst R i)

inductive Fwd (e : I) : I → Prop where
  | start : Fwd e e
  | next {i j} : Fwd e i → arc R i j → Fwd e j

inductive Back (e : I) : I → Prop where
  | start : Back e e
  | prev {i j} : Back e j → arc R i j → Back e i

variable {R} {i j e : I}

theorem blocked (p : 0 < R.k i) (q : 0 < R.k j)
    (meet : dst R i = R.src j) (no : ¬arc R i j) : j = R.rev i := by
  apply Classical.byContradiction
  intro d
  exact no ⟨p,meet,by simpa [slots,PortMessages.residual,d] using q⟩

theorem fwdPos (p : 0 < R.k e) (a : Fwd R e i) : 0 < R.k i := by
  cases a with
  | start => exact p
  | next _ t =>
    have := t.2.2
    unfold slots PortMessages.residual at this
    split at this <;> omega

theorem backPos (p : 0 < R.k e) (a : Back R e i) : 0 < R.k i := by
  cases a with
  | start => exact p
  | prev _ t => exact t.1

theorem forward (p : 0 < R.k e) (one : R.k (R.rev e) = 0)
    {a : A} (w : Walk R (dst R e) a) : ∃ i, Fwd R e i ∧ dst R i = a := by
  induction w with
  | nil => exact ⟨_,.start,rfl⟩
  | @snoc j _ q ih =>
    obtain ⟨i,f,h⟩ := ih
    by_cases t : arc R i j
    · exact ⟨j,.next f t,rfl⟩
    have := blocked (fwdPos p f) q h t
    subst j
    cases f with
    | start => omega
    | next l r => exact ⟨_,l,by simp [dst,R.inv,r.2.1]⟩

theorem backward (p : 0 < R.k e) (one : R.k (R.rev e) = 0)
    {a b : A} (w : Walk R a b)
    (start : ∃ i, Back R e i ∧ R.src i = b) : ∃ i, Back R e i ∧ R.src i = a := by
  induction w with
  | nil => exact start
  | @snoc i _ q ih =>
    apply ih
    obtain ⟨j,f,h⟩ := start
    by_cases t : arc R i j
    · exact ⟨i,.prev f t,rfl⟩
    have rev := blocked q (backPos p f) h.symm t
    have r : i = R.rev j := by rw [rev,R.inv]
    subst i
    cases f with
    | start => omega
    | prev l a => exact ⟨_,l,a.2.1.symm⟩

structure Circuit (R : Rule A I) (S : I → Prop) : Prop where
  pos : ∀ i, S i → 0 < R.k i
  after : ∀ i, S i → ∃ j, S j ∧ arc R i j
  before : ∀ j, S j → ∃ i, S i ∧ arc R i j

variable {S : I → Prop}

theorem enter (p : 0 < R.k e) (one : R.k (R.rev e) = 0)
    (c : Circuit R S) (s : S j) (w : Walk R (dst R e) (R.src j)) :
    ∃ i, S i ∧ Fwd R e i := by
  apply Classical.byContradiction
  intro no
  have avoid : ∀ i, Fwd R e i → ∀ z, S z → dst R i ≠ R.src z := by
    intro i f
    induction f with
    | start =>
      intro z m h
      have q := c.pos _ m
      have d := blocked p q h (fun a => no ⟨_,m,.next .start a⟩)
      rw [d] at q
      omega
    | @next u v l t ih =>
      intro z m h
      have d := blocked (fwdPos p (.next l t)) (c.pos _ m) h
        (fun a => no ⟨_,m,.next (.next l t) a⟩)
      obtain ⟨k,b,a⟩ := c.after _ m
      apply ih k b
      rw [← a.2.1,d,R.inv]
      exact t.2.1
  obtain ⟨i,f,h⟩ := forward p one w
  exact avoid i f j s h

theorem leave (p : 0 < R.k e) (one : R.k (R.rev e) = 0)
    (c : Circuit R S) (s : S j) (w : Walk R (dst R j) (R.src e)) :
    ∃ i, S i ∧ Back R e i := by
  apply Classical.byContradiction
  intro no
  have avoid : ∀ i, Back R e i → ∀ z, S z → dst R z ≠ R.src i := by
    intro i f
    induction f with
    | start =>
      intro z m h
      have d := blocked (c.pos _ m) p h (fun a => no ⟨_,m,.prev .start a⟩)
      have q := c.pos _ m
      rw [d,R.inv] at one
      omega
    | @prev u v l t ih =>
      intro z m h
      have d := blocked (c.pos _ m) (backPos p (.prev l t)) h
        (fun a => no ⟨_,m,.prev (.prev l t) a⟩)
      obtain ⟨k,b,a⟩ := c.before _ m
      apply ih k b
      rw [← t.2.1,d,R.inv]
      exact a.2.1
  obtain ⟨i,f,h⟩ := backward p one w ⟨_,.start,rfl⟩
  exact avoid i f j s h.symm

end MixedReach
