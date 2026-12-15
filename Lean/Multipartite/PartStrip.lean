import PartCircuit

/- Logical interface after stripping private pads. Each clause has
   two strips. The first can end at a switched edge. A switch needs
   a return path to its consumer, even if its input bit is on. -/
namespace PartStrip
variable {V E : Type}

structure Net (V E : Type) where
  out : E → V
  left : E → Option V
  right : E → V

structure State (V E : Type) where
  gate : V → Prop
  path : E → Bool → Nat → Prop
  port : E → Prop
  edit : E → Prop

variable {N : Net V E} {b : E → Prop} {S : State V E} {X : V → Prop} {e : E} {v : V}

def ready (N : Net V E) (b : E → Prop) (X : V → Prop) (e : E) :=
  X (N.right e) ∧ match N.left e with
    | none => b e
    | some w => X w

def post (N : Net V E) (b : E → Prop) (X : V → Prop) :=
  ∀ v, X v → ∃ e, N.out e = v ∧ ready N b X e

def endAt (N : Net V E) (S : State V E) (e : E) : Bool → Prop
  | true => S.gate (N.right e)
  | false => match N.left e with
    | none => S.port e
    | some w => S.gate w

structure Good (N : Net V E) (b : E → Prop) (S : State V E) : Prop where
  gate : ∀ v, S.gate v → ∃ e, N.out e = v ∧ ∀ k, S.path e k 0
  start : ∀ e k, S.path e k 0 → S.gate (N.out e) ∧ S.path e (!k) 0
  along : ∀ e k i, i < 6 → (S.path e k i ↔ S.path e k (i+1))
  limit : ∀ e k i, S.path e k i → i ≤ 6
  finish : ∀ e k, S.path e k 6 → endAt N S e k
  port : ∀ e, S.port e → S.edit e ∧ S.path e false 6
  edit : ∀ e, S.edit e → N.left e = none ∧ b e ∧ S.port e

theorem path (g : Good N b S) (e : E) (k : Bool) (i : Nat) (h : i ≤ 6) :
    S.path e k i ↔ S.path e k 0 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => exact (g.along e k i (by omega)).symm.trans (ih (by omega))

theorem endpoints (g : Good N b S) (m : ∀ k, S.path e k 0) :
    ready N b S.gate e := by
  have l (k) := g.finish e k ((path g e k 6 (by decide)).mpr (m k))
  refine ⟨l true,?_⟩
  have t := l false
  cases a : N.left e with
  | none =>
    have p : S.port e := by simpa [endAt,a] using t
    exact (g.edit _ (g.port _ p).1).2.1
  | some w => simpa [endAt,a] using t

theorem project (g : Good N b S) : post N b S.gate := by
  intro i m
  obtain ⟨e,h,k⟩ := g.gate i m
  exact ⟨e,h,endpoints g k⟩

def selected (N : Net V E) (b : E → Prop) (X : V → Prop) (e : E) :=
  X (N.out e) ∧ ready N b X e

def realize (N : Net V E) (b : E → Prop) (X : V → Prop) : State V E :=
  ⟨X,fun e _ i => i ≤ 6 ∧ selected N b X e,
    fun e => N.left e = none ∧ selected N b X e,
    fun e => N.left e = none ∧ selected N b X e⟩

theorem expand (p : post N b X) : Good N b (realize N b X) := by
  constructor
  · intro v l
    obtain ⟨e,m,h⟩ := p v l
    exact ⟨e,m,fun _ => ⟨by decide,m.symm ▸ (show X v from l),h⟩⟩
  · intro e k l
    exact ⟨l.2.1,l⟩
  · intro e k i h
    exact ⟨fun a => ⟨by omega,a.2⟩,fun a => ⟨by omega,a.2⟩⟩
  · exact fun _ _ _ l => l.1
  · rintro e (_|_) ⟨_,a,r⟩
    · have v := r.2
      cases h : N.left e with
      | none =>
        have q : (realize N b X).port e := ⟨h,a,r⟩
        simpa only [endAt,h] using q
      | some w =>
        simp only [h] at v
        simpa only [endAt,h,realize] using v
    exact r.1
  · exact fun _ l => ⟨l,by decide,l.2⟩
  intro e l
  have v := l.2.2.2
  rw [l.1] at v
  exact ⟨l.1,v,l⟩

theorem exactGate (N : Net V E) (b : E → Prop) (v : V) :
    (∃ S, Good N b S ∧ S.gate v) ↔ ∃ X, post N b X ∧ X v := by
  exact ⟨fun ⟨_,g,l⟩ => ⟨_,project g,l⟩,fun ⟨_,p,l⟩ => ⟨_,expand p,l⟩⟩

theorem quiet (g : Good N b S) (no : ∀ v, ¬S.gate v) (e : E) :
    (∀ k i, ¬S.path e k i) ∧ ¬S.port e ∧ ¬S.edit e := by
  have empty (k i) : ¬S.path e k i := fun l =>
    no _ (g.start e k ((path g e k i (g.limit _ _ _ l)).mp l)).1
  have f : ¬S.port e := fun l => empty _ _ (g.port _ l).2
  exact ⟨empty,f,fun l => f (g.edit _ l).2.2⟩

open PartCircuit
def feedback (P : Program V E) : Net V (Option E) :=
  ⟨fun e => match e with | none => P.root | some i => P.dst i,
   fun e => e.map (fun i => P.src i false),
   fun e => read P e true⟩

theorem same {P : Program V E} {a : Prop} :
    post (feedback P) (fun _ => a) X ↔ Post P a X := by
  constructor
  · intro h i v
    obtain ⟨_|e,w,y,z⟩ := h i v
    · exact ⟨none,⟨z,w.symm⟩,fun _ => y⟩
    exact ⟨some e,w,fun k => by cases k; exact z; exact y⟩
  intro h i v
  obtain ⟨_|e,w,z⟩ := h i v
  · exact ⟨none,w.2.symm,z true,w.1⟩
  exact ⟨some e,w,z true,z false⟩

theorem circuit {P : Program V E} {a : Prop} {T : V → Prop} (ev : Eval P T) :
    (∃ S, Good (feedback P) (fun _ => a) S ∧ S.gate P.root) ↔ a ∧ T P.goal := by
  rw [exactGate]
  exact ⟨fun ⟨_,p,m⟩ => cycle ev (same.mp p) m,
    fun h => ⟨T,same.mpr (complete ev h),(ev _).mpr (.inl rfl)⟩⟩

theorem silent {P : Program V E} {a : Prop} {T : V → Prop} (ev : Eval P T)
    {U : State V (Option E)} (g : Good (feedback P) (fun _ => a) U)
    (no : ¬(a ∧ T P.goal)) :
    (∀ i, ¬U.gate i) ∧ ∀ e, (∀ k i, ¬U.path e k i) ∧ ¬U.port e ∧ ¬U.edit e := by
  have f (i) : ¬U.gate i := fun m => no (cycle ev (same.mp (project g)) m)
  exact ⟨f,quiet g f⟩

end PartStrip
