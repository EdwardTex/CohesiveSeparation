import LossSAT
import NetDelta

/- Petals consist of complementary literals. The common part has size r-2.
   Wide represents cardinality at least r. Only two lower bounds on size
   are needed. The finite r-subset realization is in the accompanying proof. -/
namespace SunBatch
open DeltaFamily NetDelta
variable {I A C : Type}
inductive Point (I A C : Type)
  | axis (a : A)
  | lit (i : I) (b : Bool)
  | shield (a : A)
  | clause (c : C)
open Point
abbrev SetP (I A C : Type) := SetOf (Point I A C)
def base : SetP I A C
  | axis _ | lit _ _ => True
  | _ => False
def sheet (f : I → Bool) : SetP I A C
  | axis _ => True
  | lit i b => b = f i
  | _ => False
def axes (S : SetP I A C) := ∀ a, S (axis a)
def pair (S : SetP I A C) := ∃ i, S (lit i false) ∧ S (lit i true)
def event (S : SetP I A C) := axes S ∧ pair S
structure Size (W : Family (Point I A C)) : Prop where
  mono : ∀ S T, sub S T → W S → W T
  wide : ∀ S, event S → W S
  full : ∀ f, W (sheet f)

variable (F : LossSAT.Formula I C) (W : Family (Point I A C))
def post (S : SetP I A C) := W S →
  (∀ a, S (shield a) → ¬S (axis a)) ∧
  (∀ c, S (clause c) → ¬pair S ∧ ∀ i b, S (lit i b) → ¬F c i b)
def pre (S : SetP I A C) := post F W S ∧ ¬event S

variable {F W} {S T : SetP I A C} {f : I → Bool}

theorem pure (u : sub S base) : post F W S := fun _ =>
  ⟨fun a h => (show False from u (shield a) h).elim,
   fun c h => (show False from u (clause c) h).elim⟩

theorem internal (w : Size W) (h : post F W S) (b : event S) : sub S base := by
  rintro (a|⟨i,v⟩|a|c) t
  · trivial
  · trivial
  · exact (h (w.wide _ b)).1 a t (b.1 a)
  exact (h (w.wide _ b)).2 c t |>.1 b.2

theorem baseTop [Nonempty I] (w : Size W) : maximal (post F W) base := by
  refine ⟨pure (reflSub _),fun T h u => internal w h ⟨fun a => u (axis a) trivial,?_⟩⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨i,u (lit i false) trivial,u (lit i true) trivial⟩

theorem births [Nonempty I] (w : Size W) :
    change (post F W) (pre F W) S ↔ S = base := by
  constructor
  · rintro ⟨m,n⟩
    have e : event S := Classical.byContradiction fun t =>
      n ⟨⟨m.1,t⟩,fun T h => m.2 T h.1⟩
    have b := internal w m.1 e
    exact antisym b (m.2 _ (pure (reflSub _)) b)
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨baseTop w,fun m => m.1.2 ⟨fun _ => trivial,i,trivial,trivial⟩⟩

theorem kept : pre F W (sheet (A:=A) f) := by
  refine ⟨pure ?_,?_⟩
  · rintro (_|_|_|_) p <;> simp_all [sheet,base]
  rintro ⟨_,i,u,v⟩
  exact Bool.false_ne_true ((show false = f i from u).trans (Eq.symm v))

theorem complete (m : maximal (pre F W) S) (u : sub S base) :
    ∃ f, S = sheet f := by
  classical
  have a : axes S := by
    intro z
    apply Classical.byContradiction
    intro no
    let T := put S (shield z)
    have b : pre F W T := by
      have n : ¬T (axis z) := fun p => no (p.resolve_right (by simp))
      refine ⟨fun _ => ⟨?_,?_⟩,fun p => n (p.1 z)⟩
      · rintro i (h|h)
        · exact (show False from u (shield i) h).elim
        exact (Point.shield.inj h).symm ▸ n
      rintro c (h|h)
      · exact (show False from u (clause c) h).elim
      contradiction
    exact (show False from u _ (m.2 T b (fun _ q => .inl q) _ (.inr rfl)))
  let g := fun i => decide (S (lit i true))
  have s : sub S (sheet g) := by
    rintro (z|⟨i,b⟩|z|c) h
    · trivial
    · cases b
      · have d : ¬S (lit i true) := fun p => m.1.2 ⟨a,i,h,p⟩
        simp [sheet,g,d]
      simp [sheet,g,h]
    · exact u _ h
    exact u _ h
  exact ⟨g,antisym s (m.2 _ kept s)⟩

theorem assignment (w : Size W) :
    maximal (pre F W) (sheet f) ↔ LossSAT.Sat F f := by
  constructor
  · intro m c
    apply Classical.byContradiction
    intro bad
    let T : SetP I A C := put (sheet f) (clause c)
    have n : ¬pair T := by
      rintro ⟨i,p,q⟩
      exact (kept (F:=F) (W:=W) (f:=f)).2 ⟨fun _ => trivial,i,
        p.resolve_right (by simp),q.resolve_right (by simp)⟩
    have b : pre F W T := by
      refine ⟨fun _ => ⟨?_,?_⟩,fun z => n z.2⟩
      · rintro a (p|p) <;> simp [sheet] at p
      rintro d (p|p)
      · contradiction
      have e := Point.clause.inj p
      subst d
      refine ⟨n,?_⟩
      rintro i b (q|q) v
      · exact bad ⟨i,(show b = f i from q) ▸ v⟩
      contradiction
    exact m.2 T b (fun _ t => .inl t) (clause c) (.inr rfl)
  intro sat
  refine ⟨kept,fun T h u => ?_⟩
  have l := h.1 (w.mono _ _ u (w.full f))
  have a : axes T := fun z => u (axis z) trivial
  have v (i) : T (lit i (f i)) := u _ rfl
  rintro (z|⟨i,b⟩|z|c) t
  · trivial
  · change b = f i
    have y := v i
    cases b <;> cases e : f i <;> try rfl
    · rw [e] at y
      exact (h.2 ⟨a,i,t,y⟩).elim
    rw [e] at y
    exact (h.2 ⟨a,i,y,t⟩).elim
  · exact l.1 z t (a z)
  obtain ⟨i,r⟩ := sat c
  exact (l.2 c t).2 i _ (v i) r

theorem losses [Nonempty I] (w : Size W) :
    change (pre F W) (post F W) S ↔ ∃ f, LossSAT.Sat F f ∧ S = sheet f := by
  constructor
  · rintro ⟨m,n⟩
    have u : sub S base := by
      apply Classical.byContradiction
      intro b
      apply n
      refine ⟨m.1.1,fun T t s => m.2 T ⟨t,fun e => b (comp s (internal w t e))⟩ s⟩
    obtain ⟨g,rfl⟩ := complete m u
    exact ⟨g,(assignment w).mp m,rfl⟩
  rintro ⟨g,t,rfl⟩
  have m : maximal (pre F W) (sheet g) := (assignment w).mpr t
  have b : sub (sheet (A:=A) (C:=C) g) base := by
    rintro (_|_|_|_) h <;> simp_all [sheet,base]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨m,fun p =>
    let a := p.2 _ (pure (reflSub _)) b
    m.1.2 ⟨fun _ => trivial,i,a (lit i false) trivial,a (lit i true) trivial⟩⟩

theorem injective {g : I → Bool} (e : sheet (A:=A) (C:=C) f = sheet g) : f = g := by
  funext i
  have h : sheet (A:=A) (C:=C) f (lit i (f i)) := rfl
  rw [e] at h
  exact h
end SunBatch
