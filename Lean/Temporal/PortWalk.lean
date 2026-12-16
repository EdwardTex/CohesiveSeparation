import TagWalk

namespace PortWalk
open TagCone TagWalk
variable {V A : Type}

inductive Spoke (V A : Type)
| root (v : V)
| send (e : A)
| mid (e : A)
| recv (e : A)

open Spoke

variable (src dst : A → V)
-- Equal physical endpoints identify different events only at ports.
def key : Spoke V A → (V ⊕ (V ⊕ (A ⊕ V)))
  | root v => .inl v
  | send e => .inr (.inl (src e))
  | mid e => .inr (.inr (.inl e))
  | recv e => .inr (.inr (.inr (dst e)))

def adj : Rel (Spoke V A)
  | root v, send e | send e, root v => src e = v
  | root v, recv e | recv e, root v => dst e = v
  | mid a, send e | send e, mid a => e = a
  | mid a, recv e | recv e, mid a => e = a
  | _, _ => False

def valid (enabled : A → Prop) : Spoke V A → Prop
  | mid e => enabled e
  | _ => True

def full (enabled R : A → Prop) (v : V) :=
  (∃ e, src e = v ∧ enabled e ∧ R e) ∧ (∃ e, dst e = v ∧ enabled e ∧ R e)

def through (enabled : A → Prop) (v : V) :=
  ∃ S : V → Prop, S v ∧ ∀ w, S w →
    full src dst enabled (fun e => S (src e) ∧ S (dst e)) w

variable {src dst} {P : Spoke V A → Prop} {enabled : A → Prop}

theorem fork {v : V} (h : two (key src dst)
    (fun y => adj src dst (root v) y ∧ P y)) :
    (∃ e, src e = v ∧ P (send e)) ∧ (∃ e, dst e = v ∧ P (recv e)) := by
  obtain ⟨a,b,⟨i,p⟩,⟨j,q⟩,n⟩ := h
  cases a <;> cases b <;> simp [adj,key] at i j n
  · exact absurd (i.trans j.symm) n
  · exact ⟨⟨_,i,p⟩,⟨_,j,q⟩⟩
  · exact ⟨⟨_,j,q⟩,⟨_,i,p⟩⟩
  · exact absurd (i.trans j.symm) n

theorem both {a b : Spoke V A}
    (h : two (key src dst) (fun y => (y = a ∨ y = b) ∧ P y)) : P a ∧ P b := by
  obtain ⟨u,v,⟨rfl|rfl,p⟩,⟨rfl|rfl,q⟩,n⟩ := h
  · exact absurd rfl n
  · exact ⟨p,q⟩
  · exact ⟨q,p⟩
  · exact absurd rfl n

abbrev closed (src dst : A → V) (enabled : A → Prop) (P : Spoke V A → Prop) :=
  dense (adj src dst) (fun _ : Unit => 2) (fun _ => key src dst) (valid enabled) P

theorem internal (h : closed src dst enabled P) (e : A)
    (m : P (send e) ∨ P (mid e) ∨ P (recv e)) :
    enabled e ∧ P (root (src e)) ∧ P (root (dst e)) := by
  have o : P (send e) → P (root (src e)) ∧ P (mid e) := by
    intro p
    have eq : adj src dst (send e) = fun y => y = root (src e) ∨ y = mid e := by
      funext y
      cases y <;> simp [adj,eq_comm]
    have a := pair.mp (h _ p).2
    rw [eq] at a
    exact both a
  have i : P (recv e) → P (root (dst e)) ∧ P (mid e) := by
    intro p
    have eq : adj src dst (recv e) = fun y => y = root (dst e) ∨ y = mid e := by
      funext y
      cases y <;> simp [adj,eq_comm]
    have a := pair.mp (h _ p).2
    rw [eq] at a
    exact both a
  have p : P (mid e) := m.elim (fun q => (o q).2) (fun r => r.elim id (fun q => (i q).2))
  have eq : adj src dst (mid e) = fun y => y = send e ∨ y = recv e := by
    funext y
    cases y <;> simp [adj]
  have a := pair.mp (h _ p).2
  rw [eq] at a
  exact ⟨(h _ p).1,(o (both a).1).1,(i (both a).2).1⟩

theorem exactRoot (v : V) :
    core (adj src dst) (fun _ : Unit => 2) (fun _ => key src dst)
      (valid enabled) (root v) ↔ through src dst enabled v := by
  constructor
  · rintro ⟨P,h,p⟩
    refine ⟨fun w => P (root w),p,fun w q => ?_⟩
    obtain ⟨⟨a,d,r⟩,⟨b,f,s⟩⟩ := fork (pair.mp (h _ q).2)
    exact ⟨⟨a,d,internal h a (.inl r)⟩,⟨b,f,internal h b (.inr (.inr s))⟩⟩
  rintro ⟨S,p,h⟩
  let R := fun e => enabled e ∧ S (src e) ∧ S (dst e)
  let T : Spoke V A → Prop
    | root w => S w
    | send e | mid e | recv e => R e
  refine ⟨T,?_,p⟩
  intro a q
  cases a with
  | root w =>
    obtain ⟨⟨e,d,r⟩,⟨f,g,s⟩⟩ := h w q
    exact ⟨trivial,pair.mpr ⟨send e,recv f,⟨d,r⟩,⟨g,s⟩,by simp [key]⟩⟩
  | send e =>
    change R e at q
    exact ⟨trivial,pair.mpr ⟨root (src e),mid e,⟨rfl,q.2.1⟩,⟨rfl,q⟩,by simp [key]⟩⟩
  | recv e =>
    change R e at q
    exact ⟨trivial,pair.mpr ⟨root (dst e),mid e,⟨rfl,q.2.2⟩,⟨rfl,q⟩,by simp [key]⟩⟩
  | mid e =>
    change R e at q
    exact ⟨q.1,pair.mpr ⟨send e,recv e,⟨rfl,q⟩,⟨rfl,q⟩,by simp [key]⟩⟩


-- A layered network has a single possible backwards arc f.
inductive Route (src dst : A → V) (f : A) (s : V) : V → Prop
  | start : Route src dst f s s
  | step (e : A) : e ≠ f → Route src dst f s (src e) → Route src dst f s (dst e)

variable {f : A} {s t : V}

theorem chain (p : Route src dst f s t) :
    ∃ S : V → Prop, S s ∧ S t ∧ ∀ v, S v →
      (v = t ∨ ∃ e, src e = v ∧ S (dst e)) ∧
      (v = s ∨ ∃ e, dst e = v ∧ S (src e)) := by
  induction p with
  | start => exact ⟨fun v => v = s,rfl,rfl,fun _ h => ⟨.inl h,.inl h⟩⟩
  | step e _ _ ih =>
    obtain ⟨S,a,b,h⟩ := ih
    refine ⟨fun v => S v ∨ v = dst e,.inl a,.inr rfl,?_⟩
    rintro v (q|rfl)
    · constructor
      · right
        rcases (h v q).1 with rfl|⟨i,r,w⟩
        · exact ⟨e,rfl,.inr rfl⟩
        exact ⟨i,r,.inl w⟩
      · rcases (h v q).2 with r|⟨i,r,w⟩
        · exact .inl r
        exact .inr ⟨i,r,.inl w⟩
    exact ⟨.inl rfl,.inr ⟨e,rfl,.inl b⟩⟩

theorem exitArc {rank : V → Nat} (inc : ∀ e, e ≠ f → rank (src e) < rank (dst e))
    {S : V → Prop} (out : ∀ v, S v → ∃ e, src e = v ∧ enabled e ∧ S (dst e))
    {n : Nat} (bound : ∀ v, rank v ≤ n) (fuel : Nat) (v : V)
    (p : S v) (m : n < rank v + fuel) (r : Route src dst f s v) :
    enabled f ∧ Route src dst f s (src f) := by
  induction fuel generalizing v with
  | zero => have := bound v; omega
  | succ _ ih =>
    obtain ⟨e,d,h,q⟩ := out v p
    subst v
    by_cases a : e = f
    · subst e
      exact ⟨h,r⟩
    have := inc e a
    exact ih _ q (by omega) (.step e a r)

theorem reachability {rank : V → Nat} (inc : ∀ e, e ≠ f → rank (src e) < rank (dst e))
    {n : Nat} (bound : ∀ v, rank v ≤ n) (onPath : ∀ e, e ≠ f → enabled e) :
    core (adj src dst) (fun _ : Unit => 2) (fun _ => key src dst)
      (valid enabled) (root (dst f)) ↔ enabled f ∧ Route src dst f (dst f) (src f) := by
  rw [exactRoot]
  constructor
  · rintro ⟨S,p,h⟩
    refine exitArc inc (S := S) ?_ bound (n+1) _ p (by omega) .start
    intro v q
    obtain ⟨e,d,r,_,u⟩ := (h v q).1
    exact ⟨e,d,r,u⟩
  rintro ⟨on,r⟩
  classical
  have all : ∀ e, enabled e := fun e => if c : e = f then c.symm ▸ on else onPath e c
  obtain ⟨S,a,b,h⟩ := chain r
  refine ⟨S,a,fun v q => ⟨?_,?_⟩⟩
  · rcases (h v q).1 with rfl|⟨e,d,u⟩
    · exact ⟨f,rfl,on,b,a⟩
    exact ⟨e,d,all e,d.symm ▸ q,u⟩
  · rcases (h v q).2 with rfl|⟨e,d,u⟩
    · exact ⟨f,rfl,on,b,a⟩
    exact ⟨e,d,all e,u,d.symm ▸ q⟩

end PortWalk
