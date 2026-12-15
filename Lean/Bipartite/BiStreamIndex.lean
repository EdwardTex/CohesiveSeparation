import BiStreamScan

namespace BiStream
open Cone BlockTools DeltaFamily
variable {R C : Type} {S W : SetOf C} {j : C}

/- A certificate keeps all elements until it has three distinct ones.
   A union of several certificates need not itself have bounded size. -/
def sample (S W : SetOf C) := sub W S ∧ (Many 3 W ∨ sub S W)

theorem exactSmall (h : sample S W) {k : Nat} (b : k ≤ 3) : Many k W ↔ Many k S :=
  ⟨mono h.1,fun t => h.2.elim (weaken b) (fun a => mono a t)⟩

theorem remember (h : sample S W) (j : C) (few : ¬Many 3 W) :
    sample (put S j) (put W j) := by
  have e := antisym h.1 (h.2.resolve_left few)
  rw [e]
  exact ⟨reflSub _,.inr (reflSub _)⟩

theorem full (h : sample S W) (j : C) (many : Many 3 W) : sample (put S j) W :=
  ⟨fun i t => .inl (h.1 i t),.inl many⟩

/- Time zero is the epoch base. Timestamps beyond now denote absent cells.
   A segment (l,h] uses classifications as of h, even after h has passed. -/
abbrev Clock (R C : Type) := R → C → Nat
variable (f : Clock R C) (t now : Nat)

def edited (r : R) (l h : Nat) (j : C) := l < f r j ∧ f r j ≤ h
def dirty (h : Nat) (j : C) := Many t (fun i => edited f i 0 h j)
def tracked (h : Nat) (i : R) :=
  Many t (fun j => f i j = 0) ∨ Many t (edited f i 0 h)
def early (i : R) (j : C) :=
  ¬Many t (fun k => f i k = 0) ∧ ¬Many t (edited f i 0 (f i j))
def realPair (x i : R) (j : C) := f x j ≤ now ∧ f i j ≤ now
def localSet (l h : Nat) (x i : R) (j : C) :=
  edited f x l h j ∧ ¬dirty f t h j ∧ f i j ≤ h

structure Partition (now : Nat) where
  part : Nat → Nat → Prop
  prior : ∀ l h, part l h → h ≤ now
  cover : ∀ k, 0 < k → k ≤ now → ∃ l h, part l h ∧ l < k ∧ k ≤ h

abbrev Tables (R C : Type) := Nat → Nat → R → R → SetOf C
variable {now} (p : Partition now) (table : Tables R C)

/- For an initially light row we actually scan the base plus the first t
   edits. The predicate early only requires a subset of this buffer. -/
def retrieve (x i : R) (j : C) :=
  (f x j = 0 ∧ f i j = 0) ∨
  (realPair f now x i j ∧ (dirty f t now j ∨ early f t i j)) ∨
  ∃ l h, p.part l h ∧
    ((¬Many t (edited f x l h) ∧ edited f x l h j ∧ f i j ≤ now) ∨
     (Many t (edited f x l h) ∧ tracked f t h i ∧ table l h x i j))

def answer (x i : R) := union (retrieve f t p table x i) (retrieve f t p table i x)

def valid := ∀ l h, p.part l h → ∀ x i, x ≠ i → Many t (edited f x l h) →
    tracked f t h i → sample (localSet f t l h x i) (table l h x i)

variable {f t p table} {x i : R}

theorem sound (v : valid f t p table) (ne : x ≠ i) (a : retrieve f t p table x i j) :
    realPair f now x i j := by
  unfold realPair
  rcases a with ⟨r,s⟩|⟨b,_⟩|⟨l,h,k,r⟩
  · omega
  · exact b
  · have u := p.prior _ _ k
    rcases r with ⟨_,⟨_,m⟩,g⟩|⟨m,g,y⟩
    · omega
    · obtain ⟨⟨_,r⟩,_,z⟩ := (v l h k x i ne m g).1 _ y
      omega

theorem later (v : valid f t p table) (ne : x ≠ i)
    (a : f i j ≤ f x j) (e : f x j ≤ now) :
    retrieve f t p table x i j ∨ Many 3 (retrieve f t p table x i) := by
  by_cases zero : f x j = 0
  · exact .inl (.inl ⟨zero,by omega⟩)
  obtain ⟨l,h,k,r,s⟩ := p.cover (f x j) (by omega) e
  have pair : realPair f now x i j := ⟨e,by omega⟩
  by_cases d : dirty f t now j
  · exact .inl (.inr (.inl ⟨pair,.inl d⟩))
  by_cases b : tracked f t h i
  · by_cases m : Many t (edited f x l h)
    · have lift : sub (table l h x i) (retrieve f t p table x i) :=
        fun _ w => .inr (.inr ⟨l,h,k,.inr ⟨m,b,w⟩⟩)
      rcases (v _ _ k _ _ ne m b).2 with w|w
      · exact .inr (mono lift w)
      · have u := p.prior _ _ k
        have clean : ¬dirty f t h j := fun z =>
          d (mono (fun _ g => ⟨g.1,Nat.le_trans g.2 u⟩) z)
        exact .inl (lift _ (w _ ⟨⟨r,s⟩,clean,by omega⟩))
    · exact .inl (.inr (.inr ⟨l,h,k,.inl ⟨m,⟨r,s⟩,by omega⟩⟩))
  · have earlyHit : early f t i j := by
      refine ⟨fun z => b (.inl z),fun z => b (.inr (mono ?_ z))⟩
      exact fun _ g => ⟨g.1,Nat.le_trans g.2 (Nat.le_trans a s)⟩
    exact .inl (.inr (.inl ⟨pair,.inr earlyHit⟩))

theorem combine (v : valid f t p table) (ne : x ≠ i) :
    sample (realPair f now x i) (answer f t p table x i) := by
  constructor
  · intro j a
    rcases a with u|u
    · exact sound v ne u
    · exact And.symm (sound v ne.symm u)
  · by_cases w : Many 3 (answer f t p table x i)
    · exact .inl w
    right
    intro j a
    rcases Nat.le_total (f i j) (f x j) with b|b
    · exact .inl ((later v ne b a.1).resolve_right fun h => w (mono (fun _ u => .inl u) h))
    · exact .inr ((later v ne.symm b a.2).resolve_right fun h => w (mono (fun _ u => .inr u) h))

theorem capped (v : valid f t p table) (ne : x ≠ i) {k : Nat} (b : k ≤ 3) :
    Many k (answer f t p table x i) ↔ Many k (realPair f now x i) :=
  exactSmall (combine v ne) b
end BiStream
