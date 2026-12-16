import ProbePalette

namespace CoreForest
open TraceUnion ProbePalette

variable {V : Type} {B G U D : Host V} {a j l : Nat}

def hit (B G : Host V) (k : Nat) := ∃ W, gains B G k W
def cut (B U : Host V) (a : Nat) : Host V :=
  fun e => B e ∨ (U e ∧ entire B a e)

def allowed (B U : Host V) (R : Nat → Prop) :=
  ¬ R 0 ∧ ∀ j, R j → ∀ a, a < j → ¬ R a → hit B (cut B U a) j

theorem mono (incG : sub G D) (h : hit B G j) : hit B D j := by
  obtain ⟨W,s,t⟩ := h
  refine ⟨W,?_,t⟩
  intro v m
  apply BlockTools.mono _ (s v m)
  exact fun e u => ⟨incG e u.1,u.2⟩

-- Any added records internal to the original layer are redundant there.
theorem inside (base : sub B D) (same : ∀ e, G e → D e ∨ entire B j e)
    (h : hit B G j) : hit B D j := by
  obtain ⟨W,s,x,m,n⟩ := h
  refine ⟨joins W (atLevel B j),?_,x,Or.inl m,n⟩
  intro v hv
  by_cases old : atLevel B j v
  · obtain ⟨T,t,b⟩ := old
    apply BlockTools.mono _ (t v b)
    exact fun e u => ⟨base e u.1,u.2.1,fun w z => Or.inr ⟨T,t,u.2.2 w z⟩⟩
  · apply BlockTools.mono _ (s v (hv.resolve_right old))
    intro e u
    exact ⟨(same e u.1).resolve_right (fun p => old (p v u.2.1)),
      u.2.1,fun w z => Or.inl (u.2.2 w z)⟩

theorem separator (up : sub G U) (h : hit B G j) (lt : a < j) (gap : ¬hit B G a) :
    hit B (cut B U a) j := by
  obtain ⟨W,s,t⟩ := h
  have old : entire B a W := by
    intro x m
    apply Classical.byContradiction
    intro n
    exact gap ⟨W,fun v z => BlockTools.weaken (Nat.le_of_lt lt) (s v z),x,m,n⟩
  refine ⟨W,?_,t⟩
  intro v m
  apply BlockTools.mono _ (s v m)
  exact fun e u => ⟨Or.inr ⟨up e u.1,fun w z => old w (u.2.2 w z)⟩,u.2⟩

theorem necessary (B : Host V) (up : sub G U) : allowed B U (hit B G) := by
  refine ⟨?_,fun _ h _ lt gap => separator up h lt gap⟩
  rintro ⟨W,_,x,m,n⟩
  exact n (ProbePalette.zero B W x m)

-- Interpolate a first j-hit, preserving lower levels through a and every
-- previously silent higher level. The list bounds the remaining additions.
theorem first (xs : List (Edge V)) (base : sub B G) (up : sub G U)
    (gap : ¬hit B G j) (reach : hit B (cut B U a) j)
    (todo : ∀ e, U e → entire B a e → ¬entire B j e → G e ∨ e ∈ xs) :
    ∃ D, sub G D ∧ sub D U ∧ hit B D j ∧
      ∀ l, (l ≤ a ∨ j < l) → hit B D l → hit B G l := by
  classical
  induction xs generalizing G with
  | nil =>
    exfalso
    apply gap
    apply inside base _ reach
    rintro e (b|⟨u,t⟩)
    · exact Or.inl (base e b)
    · by_cases old : entire B j e
      · exact Or.inr old
      exact Or.inl ((todo e u t old).resolve_right (by simp))
  | cons e xs ih =>
    by_cases use : U e ∧ entire B a e ∧ ¬entire B j e
    · let H : Host V := fun f => G f ∨ f = e
      have ge : sub G H := fun _ => Or.inl
      have hu : sub H U := by
        rintro f (h|rfl)
        · exact up f h
        · exact use.1
      have back : ∀ l, (l ≤ a ∨ j < l) → hit B H l → hit B G l := by
        intro l side h
        rcases side with lo|hi
        · apply inside base _ h
          rintro f (t|rfl)
          · exact Or.inl t
          right
          intro v m
          obtain ⟨W,s,b⟩ := use.2.1 v m
          exact ⟨W,fun x z => BlockTools.weaken lo (s x z),b⟩
        obtain ⟨W,s,t⟩ := h
        have low : good G j W := fun x m =>
          drop s (fun _ z => z) (show loss H G e from fun _ h => h) hi m
        have miss : ¬sub e W := by
          intro sube
          apply use.2.2
          intro v m
          exact Classical.byContradiction (fun n => gap ⟨W,low,v,sube v m,n⟩)
        refine ⟨W,?_,t⟩
        intro x m
        apply BlockTools.mono _ (s x m)
        rintro f ⟨p,q,b⟩
        exact ⟨p.resolve_right (fun r => miss (r ▸ b)),q,b⟩
      by_cases win : hit B H j
      · exact ⟨H,ge,hu,win,back⟩
      have rem : ∀ f, U f → entire B a f → ¬entire B j f → H f ∨ f ∈ xs := by
        intro f u t n
        rcases todo f u t n with h|h
        · exact Or.inl (ge _ h)
        rcases List.mem_cons.mp h with r|r
        · exact Or.inl (Or.inr r)
        exact Or.inr r
      obtain ⟨D,g,d,w,z⟩ := ih (fun f b => ge f (base f b)) hu win rem
      exact ⟨D,fun f b => g f (ge f b),d,w,fun l m h => back l m (z l m h)⟩
    · apply ih base up gap
      intro f u t n
      rcases todo f u t n with h|h
      · exact Or.inl h
      rcases List.mem_cons.mp h with rfl|r
      · exact (use ⟨u,t,n⟩).elim
      exact Or.inr r

theorem lastGap {R : Nat → Prop} (z : ¬R 0) (n : Nat) :
    ∃ a, a ≤ n ∧ ¬R a ∧ ∀ i, a < i → i ≤ n → R i := by
  induction n with
  | zero => exact ⟨0,by omega,z,fun _ _ _ => by omega⟩
  | succ n ih =>
    by_cases h : R (n+1)
    · obtain ⟨a,l,g,t⟩ := ih
      refine ⟨a,by omega,g,?_⟩
      intro i u v
      by_cases e : i = n+1
      · exact e.symm ▸ h
      exact t i u (by omega)
    exact ⟨n+1,by omega,h,fun _ _ _ => by omega⟩

theorem build (xs : List (Edge V)) (base : sub B U)
    (finite : ∀ e, U e → B e ∨ e ∈ xs) {R : Nat → Prop} (ok : allowed B U R) (n : Nat) :
    ∃ G, sub B G ∧ sub G U ∧ ∀ i, hit B G i ↔ R i ∧ i ≤ n := by
  induction n with
  | zero =>
    refine ⟨B,fun _ z => z,base,?_⟩
    intro i
    constructor
    · rintro ⟨W,s,x,m,h⟩
      exact (h ⟨W,s,m⟩).elim
    · rintro ⟨h,l⟩
      obtain rfl : i = 0 := by omega
      exact (ok.1 h).elim
  | succ n ih =>
    obtain ⟨G,b,u,d⟩ := ih
    by_cases t : R (n+1)
    · obtain ⟨a,l,g,v⟩ := lastGap ok.1 n
      have gap : ¬hit B G (n+1) := fun h => by have := ((d _).mp h).2; omega
      obtain ⟨D,p,q,w,z⟩ := first xs b u gap (ok.2 _ t a (by omega) g)
        (fun f s _ _ => (finite f s).imp_left (b f))
      refine ⟨D,fun f r => p f (b f r),q,?_⟩
      intro i
      by_cases e : i = n+1
      · subst i
        exact iff_of_true w ⟨t,by omega⟩
      constructor
      · intro h
        by_cases m : i ≤ a ∨ n+1 < i
        · obtain ⟨r,s⟩ := (d i).mp (z i m h)
          exact ⟨r,by omega⟩
        exact ⟨v i (by omega) (by omega),by omega⟩
      exact fun h => mono p ((d i).mpr ⟨h.1,by omega⟩)
    refine ⟨G,b,u,?_⟩
    intro i
    rw [d]
    constructor
    · exact fun h => ⟨h.1,by omega⟩
    rintro ⟨h,l⟩
    have : i ≠ n+1 := fun e => t (e ▸ h)
    exact ⟨h,by omega⟩

end CoreForest
