import EventBand

/- A path traced backwards from one final query, presented in chronological
   order. The center may change along this path. D and L are fixed. -/
namespace EventStream
open EventBand EventRollback EventHistory
variable {V C : Type} {k q : Nat} {A D L : V → Prop} {sig : V → C}
  {m U W Z : V → V → Nat} {b : V}

def Alarm (D L : V → Prop) (W : V → V → Nat) (k : Nat) :=
  ∃ z, Core D W k z ∧ ¬ L z

-- A relevant write has its marked point in A and its other endpoint in D.
-- The affected row of the link, if any, is the marked point.
structure Move (A D L : V → Prop) (W Z : V → V → Nat) (k : Nat)
    (y g : V) : Prop where
  old : Good D W k L
  inc : ∀ a v, W a v ≤ Z a v
  action : W = Z ∨ Step D W Z k y
  contact : Core D Z k y → ¬ L y → ∀ v, Core D Z k v →
    W y v < Z y v → A y ∧ D g

theorem forward (inc : ∀ a v, W a v ≤ Z a v) :
    Alarm D L W k → Alarm D L Z k := by
  rintro ⟨z,⟨S,h,p⟩,no⟩
  exact ⟨z,⟨S,fun a x => ⟨(h _ x).1,
    expand (h _ x).2 (fun _ t => t) (fun _ _ => inc _ _)⟩,p⟩,no⟩

theorem changed {y g : V} (e : Move A D L W Z k y g)
    (last : Alarm D L Z k) (init : ¬Alarm D L W k) : A y ∧ D g := by
  rcases e.action with eq|st
  · exact False.elim (init (eq.symm ▸ last))
  obtain ⟨p,h,v,w,t⟩ := obstruction st e.old e.inc last
    (fun z a => Classical.byContradiction (fun n => init ⟨z,a,n⟩))
  exact e.contact p h v w t

-- Until the first relevant write each D column restricted to A can
-- be copied verbatim, or retained. This invariant composes.
theorem compose {n p : V → V → Nat} (s : Columns A D m n)
    (t : Columns A D n p) : Columns A D m p := by
  constructor
  · intro j d
    obtain ⟨i,a,e⟩ := t.copy j d
    obtain ⟨l,c,r⟩ := s.copy i a
    exact ⟨l,c,fun z h => (e z h).trans (r z h)⟩
  exact fun z j => Nat.le_trans (s.inc _ _) (t.inc _ _)

-- A first relevant write can be recognized locally using the snapshot
-- just before the step. n and p are physical multiplicities.
inductive Run (A D L : V → Prop) (m U : V → V → Nat)
    (k q : Nat) (sig : V → C) :
    (V → V → Nat) → (V → V → Nat) → List (V × V) → Prop
  | start : Run A D L m U k q sig m U []
  | next {n p W Z es y g} :
      Run A D L m U k q sig n W es →
      Move A D L W Z k y g →
      (¬(A y ∧ D g) → Columns A D n p) →
      (A y → D g → First A D n n k q sig g y) →
      Run A D L m U k q sig p Z ((y,g)::es)

def Mark (A D : V → Prop) (es : List (V × V)) :=
  ∃ y g, (y,g) ∈ es ∧ A y ∧ D g

def Lookup (A D : V → Prop) (m : V → V → Nat) (k q : Nat)
    (sig : V → C) (es : List (V × V)) :=
  k = 2*q ∧ ∃ y g, (y,g) ∈ es ∧ Key A D m k q sig (sig y) g

variable {es : List (V × V)} {n : V → V → Nat}

theorem trace (r : Run A D L m U k q sig n W es) :
    (Alarm D L U k → Alarm D L W k) ∧
    (Alarm D L W k → Alarm D L U k ∨ Mark A D es) ∧
    (¬Mark A D es → Columns A D m n) := by
  induction r with
  | start => exact ⟨id,Or.inl,fun _ =>
      ⟨fun j d => ⟨j,d,fun _ _ => rfl⟩,fun _ _ => Nat.le_refl _⟩⟩
  | @next n p W Z es y g _ e c _ ih =>
    have more : Mark A D es → Mark A D ((y,g)::es) := by
      rintro ⟨a,b,h,t⟩
      exact ⟨a,b,List.mem_cons_of_mem _ h,t⟩
    refine ⟨fun u => forward e.inc (ih.1 u),?_,?_⟩
    · intro a
      by_cases t : Alarm D L W k
      · exact (ih.2.1 t).imp_right more
      exact .inr ⟨y,g,List.mem_cons_self,changed e a t⟩
    · intro none
      exact compose (ih.2.2 (fun h => none (more h)))
        (c (fun h => none ⟨y,g,List.mem_cons_self,h⟩))

theorem lookup (s : Star A D m U k q b) (safe : ¬ Bad A D U k)
    (r : Run A D L m U k q sig n W es) (yes : Mark A D es) :
    Lookup A D m k q sig es := by
  induction r with
  | start =>
    obtain ⟨y,g,e,_⟩ := yes
    exact False.elim (List.not_mem_nil e)
  | @next n p W Z es y g r _ _ f ih =>
    by_cases old : Mark A D es
    · obtain ⟨a,z,j,t,h⟩ := ih old
      exact ⟨a,z,j,List.mem_cons_of_mem _ t,h⟩
    obtain ⟨z,j,t,h,d⟩ := yes
    rcases List.mem_cons.mp t with eq|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have first : First A D m n k q sig j z := by
        have u := f h d
        exact ⟨(trace r).2.2 old,u.target,u.row,u.near,u.peers⟩
      obtain ⟨a,x⟩ := EventBand.read s first safe
      exact ⟨a,z,j,List.mem_cons_self,x⟩
    exact False.elim (old ⟨z,j,t,h,d⟩)

theorem decision (s : Star A D m U k q b) (dead : ∀ a, A a → ¬ L a)
    (constant : ∀ a z, A a → sig a = sig z → A z)
    (r : Run A D L m U k q sig n W es)
    (hit : Mark A D es → Alarm D L W k) :
    Alarm D L W k ↔ Alarm D L U k ∨ Lookup A D m k q sig es := by
  constructor
  · intro yes
    by_cases ok : Alarm D L U k
    · exact .inl ok
    have no : ¬ Bad A D U k := by
      rintro ⟨a,h,p⟩
      exact ok ⟨a,p,dead a h⟩
    exact .inr (lookup s no r (((trace r).2.1 yes).resolve_left ok))
  rintro (old|⟨_,y,g,t,key⟩)
  · exact (trace r).1 old
  obtain ⟨f,p,_⟩ := key.1.2
  obtain ⟨lo,hi,_⟩ := s.quota
  let i : Fin (k-1) := ⟨0,by omega⟩
  exact hit ⟨y,g,t,constant _ _ (p i).1 (key.2.2.1 _ ⟨g,key.1,p i⟩),key.1.1⟩

end EventStream
