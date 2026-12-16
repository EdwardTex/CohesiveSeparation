import WindowTrace
import CoupleDecode

namespace WindowDecode
open DeltaFamily ForkCover RankJoin WindowTrace KnownGap CoupleGraph

variable {V : Type} {P Q : Family V} {E S W : SetOf V}

-- P is the true link, Q the subfamily certified by the local record table.
theorem escape {L J : List (SetOf V)}
    (h : hereditary P) (q : hereditary Q)
    (f : facets (restricted P W) L) (big : J.length < L.length)
    (sound : ∀ A ∈ J, P A) (visible : ∀ A, restricted P W A → Q A) :
    ∃ D : List V, D.length ≤ J.length ∧ Q (pts D) ∧ uncovered J (pts D) := by
  apply Classical.byContradiction
  intro no
  suffices c : cover (restricted P W) (J.map (trace W)) by
    have z := fit f c
    rw [List.length_map] at z
    omega
  constructor
  · intro T t
    obtain ⟨A,a,rfl⟩ := List.mem_map.mp t
    exact ⟨h _ _ (fun _ z => z.2) (sound _ a),fun _ z => z.1⟩
  · intro T t
    obtain ⟨D,b,m,g⟩ := ForkCover.separate J T
    have ok : Q (pts D) := q _ _ m (visible T t)
    have z : ∃ A ∈ J, sub (pts D) A := by
      apply Classical.byContradiction
      intro n
      exact no ⟨D,b,ok,fun A a s => n ⟨A,a,s⟩⟩
    obtain ⟨A,a,s⟩ := z
    exact ⟨_,List.mem_map.mpr ⟨A,a,rfl⟩,fun x u => ⟨t.2 x u,g A a s x u⟩⟩

-- One excluded point per not fully observed partner. The decoder never
-- computes this list. It witnesses the existence of one good sample.
theorem block (M : List (SetOf V)) (S : SetOf V) :
    ∃ D : List V, D.length ≤ M.length ∧ (∀ x ∈ D, ¬ S x) ∧
      ∀ W : SetOf V, (∀ x ∈ D, ¬ W x) → ∀ F ∈ M, sub F W → sub F S := by
  induction M with
  | nil => exact ⟨[], by simp⟩
  | cons F M ih =>
    obtain ⟨D,b,d,a⟩ := ih
    by_cases s : sub F S
    · refine ⟨D,by simp;omega,d,?_⟩
      intro W w G g t
      exact (List.mem_cons.mp g).elim (fun e => e.symm ▸ s) (fun m => a W w _ m t)
    have u : ∃ x, F x ∧ ¬ S x := by
      apply Classical.byContradiction
      intro n
      exact s fun x v => Classical.byContradiction fun t => n ⟨x,v,t⟩
    obtain ⟨x,m,n⟩ := u
    refine ⟨x::D,by simpa using b,?_,?_⟩
    · exact fun y e => (List.mem_cons.mp e).elim (fun f => f.symm ▸ n) (d y)
    intro W w G g t
    rcases List.mem_cons.mp g with rfl|i
    · exact False.elim (w x (by simp) (t x m))
    exact a W (fun y e => w y (List.mem_cons_of_mem _ e)) _ i t

def link (req cur : Family V) (E : SetOf V) : Family V :=
  fun U => active req cur (union E U)

def localTable (base cur : Family V) (S : SetOf V) : Family V :=
  fun G => base G ∨ (cur G ∧ sub G S)

variable {req base cur : Family V}

theorem her : hereditary (link req cur E) :=
  fun _ _ s g R r t => g R r (fun x m => (t x m).imp_right (s x))

theorem sound (a : ∀ G, base G → cur G) (T : SetOf V)
    (h : link req (localTable base cur S) E T) : link req cur E T :=
  fun G r t => (h G r t).elim (a G) And.left

theorem visible (M : List (SetOf V)) (history : ∀ F, mask req base cur E F → F ∈ M)
    (es : sub E S) (sw : sub S W) (ok : ∀ F ∈ M, sub F W → sub F S)
    (T : SetOf V) (t : restricted (link req cur E) W T) :
    link req (localTable base cur S) E T := by
  intro G r s
  have m := t.1 G r s
  by_cases b : base G
  · exact .inl b
  by_cases e : G = E
  · exact .inr ⟨m,e.symm ▸ es⟩
  have k : mask req base cur E G := ⟨⟨r,m,b,e⟩,fun H i h =>
    t.1 H i (fun x a => (h x a).elim Or.inl (s x))⟩
  exact .inr ⟨m,ok G (history G k) (fun x a => (s x a).elim (comp es sw x) (t.2 x))⟩

-- A certificate chosen only from oracle replies can be a false positive
-- on S itself. The conclusion uses the full preload and local records.
theorem decode {tests : Family V} (M J : List (SetOf V))
    (history : ∀ F, mask req base cur E F → F ∈ M) (es : sub E S)
    (design : ∀ D : List V, D.length ≤ M.length → (∀ x ∈ D, ¬ S x) →
      ∃ W, tests W ∧ sub S W ∧ ∀ x ∈ D, ¬ W x)
    (high : ∀ W, tests W → sub S W → ∃ L,
      facets (restricted (link req cur E) W) L ∧ J.length < L.length)
    (known : ∀ A ∈ J, link req cur E A) :
    ∃ D : List V, D.length ≤ J.length ∧
      link req (localTable base cur S) E (pts D) ∧ uncovered J (pts D) := by
  obtain ⟨D,b,n,r⟩ := block M S
  obtain ⟨W,w,s,z⟩ := design D b n
  obtain ⟨L,f,u⟩ := high W w s
  exact escape her her f u known (visible M history es s (r W z))

end WindowDecode
