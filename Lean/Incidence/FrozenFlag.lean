import LinkCopy

/- Transfer, pinning and candidate selection for the frozen link.
   Names and type predicates live on the initial graph. -/
namespace FrozenFlag
open LinkCopy
variable {V : Type} {F G H : Shadow V} {f g : V → V} {x r u v p d j : V}

def side (G H : Shadow V) (f : V → V) :=
  ∀ a b, G.edge a (f b) → H.edge a b

theorem parallelStep (l : Pull G H f) (keep : ∀ a b, G.edge a b → H.edge a b)
    (idem : ∀ b, f (f b) = f b) : side G H f := by
  intro a b e
  apply (l.edge a b).mpr
  rw [← idem b]
  exact (l.edge a (f b)).mp (keep _ _ e)

theorem step (e : Edit G H f x r) : side G H f := by
  apply parallelStep e.toPull e.keep
  intro b
  by_cases h : b = x
  · rw [h,e.shift,e.rest r e.diff]
  rw [e.rest b h,e.rest b h]

theorem compose (a : side F G f) (b : side G H g) : side F H (f ∘ g) :=
  fun i k h => b i k (a i (g k) h)

def link (F : Shadow V) (u v a : V) := F.edge a u ∧ F.edge a v

def fixed (F : Shadow V) (u v : V) (f : V → V) :=
  ∀ a, link F u v a → f a = a

theorem pin (s : side F G f) (l : Pull F G f)
    (cl : ∀ a b, link F u v a → link F u v b → a ≠ b → F.edge a b)
    (ux : f x = u) (vr : f r = v) : fixed F u v f := by
  intro a h
  have w : link F u v (f a) := by
    subst u v
    exact ⟨(l.edge a x).mp (s _ _ h.1),(l.edge a r).mp (s _ _ h.2)⟩
  exact Classical.byContradiction fun n => G.strict a (s a a (cl a _ h w (Ne.symm n)))

def extra (F : Shadow V) (u v : V) (f : V → V) (d : V) :=
  link F u v d ∧ ∃ w, f w = d ∧ w ≠ d

def early (F : Shadow V) (u v p : V) :=
  ∃ y, ¬link F u v y ∧ F.edge y p ∧ F.edge y v

theorem outside (e : early F u v p)
    (seen : ∀ y, F.edge y p → F.edge y v → link F u v (f y)) :
    ∃ d, extra F u v f d := by
  obtain ⟨y,n,a,b⟩ := e
  have h := seen _ a b
  exact ⟨f y,h,y,rfl,fun z => n (z.symm ▸ h)⟩

def kind (F : Shadow V) (u v j t : V) :=
  link F u v j ∧ F.edge t u ∧ ¬F.edge t v ∧ ¬F.edge t j ∧
  ∀ i, link F u v i → i ≠ j → F.edge t i

def crossing (F : Shadow V) (u v j k : V) :=
  j ≠ k ∧ ∃ a b, kind F u v j a ∧ kind F u v k b ∧ F.edge a b

-- The two endpoints need not be chosen canonically.
inductive Table (F : Shadow V) (u v : V) : List V → Prop
  | pair {j k} (e : crossing F u v j k) : Table F u v [j,k]
  | lone {j a} (h : kind F u v j a)
      (only : ∀ k b, kind F u v k b → k = j) : Table F u v [j]
  | skip (no : ∀ j k, ¬crossing F u v j k)
      (multiple : ∀ j a, kind F u v j a → ∃ k b, kind F u v k b ∧ k ≠ j) :
      Table F u v []

-- g gives names just before a point with name y changes to d.
-- If an adjacency to an occupied name is missing, it consumes the edit.
structure Move (F : Shadow V) (u v p d y : V) (g : V → V) : Prop where
  apart : ¬F.edge y d
  diff : y ≠ d
  alive : ∀ i, i = u ∨ i = v ∨ i = p ∨ link F u v i → ∃ t, g t = i
  one : ∀ i j, F.edge d (g i) → F.edge d (g j) →
    ¬F.edge y (g i) → ¬F.edge y (g j) → i = j

variable {y : V}

theorem paid (s : Move F u v p d y g) {i k : V} (a : ∃ t, g t = i)
    (b : ∃ t, g t = k) (e : F.edge d i) (h : F.edge d k)
    (miss : ¬F.edge y i) (diff : k ≠ i) : F.edge y k := by
  obtain ⟨l,rfl⟩ := a
  obtain ⟨r,rfl⟩ := b
  exact Classical.byContradiction fun n => diff (congrArg g (s.one l r e h miss n).symm)

theorem source (s : Move F u v p d y g)
    (cl : ∀ a b, link F u v a → link F u v b → a ≠ b → F.edge a b)
    (h : link F u v d) (dp : F.edge d p) (vu : v ≠ u) (pu : p ≠ u) (ne : ¬early F u v p) :
    kind F u v d y := by
  have out : ¬link F u v y := fun a => s.apart (cl y d a h s.diff)
  have hu : F.edge y u := by
    apply Classical.byContradiction
    intro n
    have m := s.alive u (.inl rfl)
    exact ne ⟨y,out,paid s m (s.alive p (.inr (.inr (.inl rfl)))) h.1 dp n pu,
      paid s m (s.alive v (.inr (.inl rfl))) h.1 h.2 n vu⟩
  have hv : ¬F.edge y v := fun a => out ⟨hu,a⟩
  refine ⟨h,hu,hv,s.apart,fun i l neq => ?_⟩
  exact paid s (s.alive v (.inr (.inl rfl))) (s.alive i (.inr (.inr (.inr l))))
    h.2 (cl d i h l neq.symm) hv (fun e => F.strict v (e ▸ l.2))


-- Neighbourhoods seen on names that survive to the query only grow.
def grows (F : Shadow V) (u v : V) (f g : V → V) :=
  ∀ a i, i = u ∨ i = v ∨ link F u v i → F.edge (f a) i → F.edge (g a) i

theorem survive {w : V → V} (p1 : Pull F G f) (p2 : Pull F H g)
    (eq : g = f ∘ w) (s : side G H w)
    (alive : ∀ i, i = u ∨ i = v ∨ link F u v i → ∃ t, g t = i) :
    grows F u v f g := by
  intro a i h e
  obtain ⟨t,rfl⟩ := alive _ h
  rw [eq] at e
  exact (p2.edge _ _).mp (s a t ((p1.edge _ _).mpr e))

theorem retain {t : V} (a : grows F u v id g) (b : grows F u v g f)
    (k : kind F u v j t) (n : ¬F.edge (f t) v) (m : ¬F.edge (f t) j) :
    kind F u v j (g t) :=
  ⟨k.1,a t u (.inl rfl) k.2.1,
    fun e => n (b t _ (.inr (.inl rfl)) e),fun e => m (b t _ (.inr (.inr k.1)) e),
    fun i h l => a t i (.inr (.inr h)) (k.2.2.2.2 i h l)⟩

theorem meet {t : V} (s : Move F u v p d y g)
    (w : kind F u v d y) (k : kind F u v j (g t)) (ne : j ≠ d) :
    crossing F u v d j := by
  have h := k.2.2.2.2 d w.1 ne.symm
  have diff : g t ≠ v := by
    intro e
    exact k.2.2.2.1 (e.symm ▸ F.sym _ _ k.1.2)
  exact ⟨ne.symm,y,g t,w,k,paid s (s.alive _ (.inr (.inl rfl))) ⟨t,rfl⟩
    w.1.2 (F.sym _ _ h) w.2.2.1 diff⟩

theorem locate {L : List V} (table : Table F u v L)
    (s : Move F u v p d y g) (w : kind F u v d y)
    (stay : ∀ j t, kind F u v j t → j ≠ d → kind F u v j (g t))
    (block : ∀ j k, crossing F u v j k → j = d ∨ k = d) : d ∈ L := by
  cases table with
  | pair e =>
    rcases block _ _ e with h|h <;> simp [h]
  | lone _ only => exact List.mem_singleton.mpr (only _ _ w)
  | skip no mult =>
    obtain ⟨i,t,k,n⟩ := mult _ _ w
    exact (no d i (meet s w (stay i t k n) n)).elim

-- The geometric inputs to this interface come from the two support certificates.
structure History (F : Shadow V) (u v p : V) (f : V → V) : Prop where
  uv : v ≠ u
  pu : p ≠ u
  complete : ∀ a b, link F u v a → link F u v b → a ≠ b → F.edge a b
  adjacent : ∀ a, link F u v a → F.edge a p
  seen : ∀ y, F.edge y p → F.edge y v → link F u v (f y)
  made : ∀ d, extra F u v f d → ∃ y g, Move F u v p d y g ∧
    grows F u v id g ∧ grows F u v g f
  first : ∀ d, extra F u v f d → ∀ j t, kind F u v j t → j ≠ d →
    ¬F.edge (f t) v ∧ ¬F.edge (f t) j
  second : ∀ d, extra F u v f d → ∀ j k, crossing F u v j k → j = d ∨ k = d

theorem query {L : List V} (hist : History F u v p f) (table : Table F u v L) :
    (∃ d, extra F u v f d) ↔ early F u v p ∨ ∃ d, d ∈ L ∧ extra F u v f d := by
  constructor
  · rintro ⟨i,h⟩
    by_cases e : early F u v p
    · exact .inl e
    obtain ⟨a,w,s,l,r⟩ := hist.made i h
    have k := source s hist.complete h.1 (hist.adjacent i h.1) hist.uv hist.pu e
    refine .inr ⟨i,locate table s k ?_ (hist.second i h),h⟩
    intro j t z n
    have b := hist.first i h j t z n
    exact retain l r z b.1 b.2
  · rintro (e|⟨i,_,q⟩)
    · exact outside e hist.seen
    exact ⟨i,q⟩

theorem cost {L : List V} (table : Table F u v L) : L.length ≤ 2 := by
  cases table <;> simp

theorem tableExists (F : Shadow V) (u v : V) : ∃ L, Table F u v L := by
  classical
  by_cases pair : ∃ j k, crossing F u v j k
  · obtain ⟨j,k,h⟩ := pair
    exact ⟨_,.pair h⟩
  by_cases one : ∃ j a, kind F u v j a ∧ ∀ k b, kind F u v k b → k = j
  · obtain ⟨j,a,h,z⟩ := one
    exact ⟨_,.lone h z⟩
  refine ⟨_,.skip (fun j k e => pair ⟨j,k,e⟩) ?_⟩
  intro j a h
  exact Classical.byContradiction fun n => one ⟨j,a,h,fun k b e =>
    Classical.byContradiction fun q => n ⟨k,b,e,q⟩⟩

-- Also applies to the two-sheet cover. No other changed point can
-- have an old name adjacent to the destination of this move.
theorem realize (old : Pull F G g) (new : Pull F H f) (w z : V)
    (apart : ¬F.edge (g w) (f w)) (diff : g w ≠ f w)
    (live : ∀ i, i = u ∨ i = v ∨ i = p ∨ link F u v i → ∃ t, g t = i)
    (same : ∀ i, F.edge (f w) (g i) → f i = g i)
    (edit : ∀ i, H.edge w i → ¬G.edge w i → i = z) :
    Move F u v p (f w) (g w) g := by
  have changed : ∀ i, F.edge (f w) (g i) → ¬F.edge (g w) (g i) → i = z := by
    intro i e n
    apply edit i _ (fun h => n ((old.edge _ _).mp h))
    apply (new.edge _ _).mpr
    rw [same i e]
    exact e
  exact ⟨apart,diff,live,fun i j e h a b =>
    (changed i e a).trans (changed j h b).symm⟩

end FrozenFlag
