import PartProfile
import PartCone

/- A monotone layered circuit inside a bipartite, multipartite core.
   Colors used by gates are exclusive to one shore. On the other shore
   there is exactly one anchor of that color. -/
namespace ProfileLogic
open Part SilentCore BlockTools
open Cone (Many)
variable {I K G : Type} {n : Nat}
inductive Color (I K : Type)
  | data (i : I) (b : Bool)
  | pin (k : Bool × K)
open Color

def cap (n : Nat) : Color I K → Nat
  | data .. => n+1
  | pin _ => 1

inductive Point (I K G : Type) (n : Nat)
  | anchor (s : Bool) (c : Color I K) (i : Fin (cap n c))
  | gate (g : G)
open Point

structure Net (I K G : Type) where
  label : G → Bool × K
  limit : G → I → Bool → Nat
  need : G → Bool × K → Prop
  feed : G → G → Prop
  rank : G → Nat
  other : ∀ g k, need g k → (label g).1 ≠ k.1
  direction : ∀ g h, feed g h → need g (label h) ∧ ¬need h (label g)
  order : ∀ g h, feed g h → rank h < rank g

variable {N : Net I K G} {t : Color I K → Nat}

def col (N : Net I K G) : Point I K G n → Color I K
  | anchor _ c _ => c
  | gate g => pin (N.label g)
def side (N : Net I K G) : Point I K G n → Bool
  | anchor s _ _ => s
  | gate g => (N.label g).1

def allow (N : Net I K G) (g : G) : Color I K → Nat → Prop
  | data i b, a => a < N.limit g i b
  | pin k, _ => ¬N.need g k

def adj (N : Net I K G) : Dig (Point I K G n)
  | anchor s c _, anchor r d _ => s ≠ r ∧ c ≠ d
  | gate g, anchor s c i | anchor s c i, gate g =>
    (N.label g).1 ≠ s ∧ pin (N.label g) ≠ c ∧ allow N g c i.val
  | gate g, gate h => N.feed g h ∨ N.feed h g

theorem sym : TriangleBlock.Sym (adj (n:=n) N) := by
  intro x y; cases x <;> cases y <;> simp [adj,or_comm] <;> grind

theorem shores {x y : Point I K G n} (e : adj N x y) : side N x ≠ side N y := by
  cases x <;> cases y
  · exact e.1
  · exact Ne.symm e.1
  · exact e.1
  · exact e.elim (fun h => N.other _ _ (N.direction _ _ h).1)
      (fun h => Ne.symm (N.other _ _ (N.direction _ _ h).1))

theorem proper : Proper (col N) (adj (n:=n) N) := by
  rintro (x|x) (y|y) e
  · exact e.2
  · exact Ne.symm e.2.1
  · exact e.2.1
  · exact fun a => shores e (congrArg Prod.fst (Color.pin.inj a))

theorem free : TriangleCap.Free (adj (n:=n) N) := by
  intro x y z e f g
  have a := shores e
  have b := shores f
  have c := shores g
  cases p : side N x <;> cases q : side N y <;> cases r : side N z <;> simp_all

def fits (n : Nat) (t : Color I K → Nat) := ∀ c, t c ≤ cap n c

theorem flip {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem both (parts : ThreeParts (Color I K)) (pt : Positive t)
    {S : Point I K G n → Prop} (h : Good (col N) (adj N) t S)
    {x} (m : S x) (s : Bool) (c : Color I K) :
    ∃ y, S y ∧ side N y = s ∧ col N y = c := by
  obtain ⟨i,mi,si⟩ : ∃ i, S i ∧ side N i = s := by
    by_cases e : side N x = s
    · exact ⟨x,m,e⟩
    obtain ⟨d,a,_⟩ := parts (col N x) c
    obtain ⟨z,u,w,_⟩ := get (pt _) (h x m d a)
    exact ⟨z,u,(flip (shores w)).trans (flip e).symm⟩
  obtain ⟨d,a,b⟩ := parts (col N i) c
  obtain ⟨z,u,e,f⟩ := get (pt _) (h i mi d a)
  obtain ⟨y,v,g,l⟩ := get (pt _) (h z u c (by rw [f]; exact Ne.symm b))
  exact ⟨y,v,by rw [flip (shores g),flip (shores e),Bool.not_not,si],l⟩

theorem bounded (parts : ThreeParts (Color I K)) (pt : Positive t)
    {x : Point I K G n} (h : core (col N) (adj N) t x) : fits n t := by
  obtain ⟨S,m,g⟩ := h
  intro c
  let s := match c with
    | pin k => k.1
    | data .. => false
  obtain ⟨d,a,_⟩ := parts c c
  obtain ⟨y,u,p,q⟩ := both parts pt g m s d
  have w := g y u c (by rw [q]; exact Ne.symm a)
  apply finite (P:=fun _ => True)
  apply Cone.mapMany (fun z i => z = anchor (!s) c i) _ _ w
  · rintro (⟨r,l,i⟩|j) ⟨_,e,eq⟩
    · change l = c at eq
      subst l
      have b := shores e
      change side N y ≠ r at b
      have rs : r = !s := by rw [p] at b; exact flip b
      exact ⟨i,trivial,by rw [rs]⟩
    · change pin (N.label j) = c at eq
      have b := shores e
      exact (b (p.trans (by simp [s,←eq,side]))).elim
  · exact fun _ _ _ a b => a.trans b.symm

def Eval (N : Net I K G) (t : Color I K → Nat) (U : G → Prop) :=
  ∀ g, U g ↔ (∀ i b, t (data i b) ≤ N.limit g i b) ∧
     ∀ k, N.need g k → ∃ h, N.feed g h ∧ N.label h = k ∧ U h

def keep (U : G → Prop) : Point I K G n → Prop
  | anchor .. => True
  | gate g => U g

variable {U : G → Prop}

theorem supply (le : fits n t) (s : Bool) (c : Color I K)
    {P : Point I K G n → Prop}
    (p : ∀ i : Fin (cap n c), i.val < t c → P (anchor s c i)) : Many (t c) P := by
  refine ⟨fun i => anchor s c (Fin.castLE (le c) i),fun i => p _ i.isLt,?_⟩
  intro i j e
  have h := Point.anchor.inj e
  have a : Fin.castLE (le c) i = Fin.castLE (le c) j := eq_of_heq h.2.2
  exact Fin.ext (congrArg (fun z : Fin (cap n c) => z.val) a)

theorem expand (le : fits n t) (ev : Eval N t U) :
    Good (col N) (adj N) t (keep (n:=n) U) := by
  rintro (⟨s,d,i⟩|g) m c p
  · exact supply le (!s) c (fun _ _ => ⟨trivial,⟨by simp,p⟩,rfl⟩)
  obtain ⟨bound,inputs⟩ := (ev g).mp m
  cases c with
  | data i b =>
    exact supply le (!(N.label g).1) _ (fun j h =>
      ⟨trivial,⟨by simp,p,Nat.lt_of_lt_of_le h (bound i b)⟩,rfl⟩)
  | pin k =>
    by_cases q : N.need g k
    · obtain ⟨h,e,d,u⟩ := inputs _ q
      exact weaken (le _) (one (v:=gate h) ⟨u,.inl e,congrArg pin d⟩)
    exact supply le (!(N.label g).1) _ (fun j h => ⟨trivial,⟨by simp,p,q⟩,rfl⟩)

theorem sound (pt : Positive t) (ev : Eval N t U)
    {S : Point I K G n → Prop} (h : Good (col N) (adj N) t S) (g : G)
    (m : S (gate g)) : U g := by
  induction g using (measure N.rank).wf.induction with
  | h g ih =>
    apply (ev g).mpr
    constructor
    · intro i b
      have w := h _ m (data i b) (by simp [col])
      apply finite (P:=fun _ => True)
      apply Cone.mapMany (fun z j => ∃ l : Fin (cap n (data (K:=K) i b)),
        z = anchor (!(N.label g).1) (data i b) l ∧ l.val = j.val) _ _ w
      · rintro (⟨s,d,l⟩|u) ⟨_,e,p⟩
        · change d = data i b at p
          subst d
          exact ⟨⟨l.val,e.2.2⟩,trivial,l,by rw [flip e.1],rfl⟩
        · contradiction
      · rintro _ _ j ⟨l,rfl,a⟩ ⟨k,rfl,c⟩
        rw [show l = k from Fin.ext (a.trans c.symm)]
    · intro k q
      have ne : pin (I:=I) (N.label g) ≠ pin k :=
        fun a => N.other _ _ q (congrArg Prod.fst (Color.pin.inj a))
      obtain ⟨z,l,e,p⟩ := get (pt _) (h _ m (pin k) ne)
      rcases z with ⟨s,c,j⟩|u
      · change c = pin k at p
        subst c
        exact (e.2.2 q).elim
      · have a := Color.pin.inj p
        have w := e.resolve_right (fun r => (N.direction _ _ r).2 (a.symm ▸ q))
        exact ⟨u,w,a,ih _ (N.order _ _ w) l⟩

theorem profile (parts : ThreeParts (Color I K)) (pt : Positive t) (ev : Eval N t U)
    (x : Point I K G n) :
    core (col N) (adj N) t x ↔ fits n t ∧ keep U x := by
  constructor
  · intro m
    refine ⟨bounded parts pt m,?_⟩
    obtain ⟨S,p,h⟩ := m
    cases x
    · trivial
    · exact sound pt ev h _ p
  · rintro ⟨f,k⟩
    exact ⟨_,k,expand f ev⟩
end ProfileLogic
