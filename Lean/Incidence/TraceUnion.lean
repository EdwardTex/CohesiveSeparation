import StarSplice

namespace TraceUnion
open Cone
abbrev Edge (V : Type) := V → Prop
abbrev Host (V : Type) := Edge V → Prop
variable {V : Type} {B G H D : Host V} {e f S T U : Edge V}
  {x z : V} {k l : Nat}

def sub (a b : Edge V) := ∀ v, a v → b v
def joins (a b : Edge V) := fun v => a v ∨ b v
def inc (G : Host V) (S : Edge V) (x : V) (e : Edge V) := G e ∧ e x ∧ sub e S
def good (G : Host V) (k : Nat) (S : Edge V) := ∀ x, S x → Many k (inc G S x)
def gains (B G : Host V) (k : Nat) (S : Edge V) :=
  good G k S ∧ ∃ x, S x ∧ ¬∃ W, good B k W ∧ W x
def quiet (B D : Host V) := ∀ k S, ¬gains B D k S
def loss (G D : Host V) (e : Edge V) := ∀ a, G a → D a ∨ a = e

theorem exclude (n : quiet B D) (p : gains B G k S) (i : sub S U) : ¬good D k U := by
  obtain ⟨_,x,h,m⟩ := p
  exact fun t => n k U ⟨t,x,i _ h,m⟩

theorem avoid (s : good G k S) (i : sub S U) (d : loss G D e)
    (m : S x) (no : ¬e x) : Many k (inc D U x) := by
  apply BlockTools.mono _ (s _ m)
  rintro a ⟨g,t,u⟩
  exact ⟨(d a g).resolve_right (fun eq => no (eq ▸ t)),t,fun v h => i v (u v h)⟩

theorem must (p : gains B G k S) (n : quiet B D) (d : loss G D e) : sub e S := by
  intro z ez
  apply Classical.byContradiction
  intro miss
  apply exclude n p (U := S) (fun _ t => t)
  intro v h
  apply BlockTools.mono _ (p.1 v h)
  rintro a ⟨g,t,u⟩
  exact ⟨(d a g).resolve_right (fun eq => miss (u _ (eq.symm ▸ ez))),t,u⟩

theorem drop (s : good G l S) (i : sub S U) (d : loss G D e) (lt : k < l)
    (m : S x) : Many k (inc D U x) := by
  apply BlockTools.mono _ (StarBarrier.skipOne (BlockTools.weaken lt (s _ m)) e)
  rintro a ⟨⟨g,t,u⟩,ne⟩
  exact ⟨(d _ g).resolve_right ne,t,fun v h => i v (u v h)⟩

theorem higher (p : gains B G k S) (q : gains B H l T)
    (n : quiet B D) (d : loss G D e) (b : loss H D e) : ¬k < l := by
  intro lt
  apply exclude n p (U := joins S T) (fun _ => Or.inl)
  intro x m
  by_cases t : T x
  · exact drop q.1 (fun _ => Or.inr) b lt t
  · exact avoid p.1 (fun _ => Or.inl) d (m.resolve_right t) (fun r => t (must q n b x r))

theorem align (p : gains B G k S) (q : gains B H l T)
    (n : quiet B D) (d : loss G D e) (b : loss H D e) : k = l :=
  Nat.le_antisymm (Nat.le_of_not_lt (higher q p n b d)) (Nat.le_of_not_lt (higher p q n d b))

theorem replace (s : good G k S) (i : sub S U) (d : loss G D e)
    (m : S x) (h : inc D U x f) (fresh : ¬inc G S x f) : Many k (inc D U x) := by
  apply StarSplice.pay (b := e) f (s _ m) h fresh
  rintro a ⟨g,t,u⟩
  rcases d _ g with yes | eq
  · exact Or.inl ⟨yes,t,fun v w => i v (u v w)⟩
  · exact Or.inr eq

-- Any missing vertex z supplies a replacement hyperedge to each endpoint.
theorem force (p : gains B G k S) (q : gains B H l T)
    (n : quiet B D) (d : loss G D e) (b : loss H D e)
    (tz : T z) (fill : ∀ x, e x → ∃ a, D a ∧ a x ∧ a z ∧ ∀ w, a w → e w ∨ w = z) : S z := by
  have eq := align p q n d b
  subst l
  apply Classical.byContradiction
  intro miss
  apply exclude n p (U := joins S T) (fun _ => Or.inl)
  intro x m
  by_cases ex : e x
  · obtain ⟨a,h,t,u,v⟩ := fill x ex
    exact replace p.1 (fun _ => Or.inl) d (must p n d _ ex) ⟨h,t,fun w aw => (v w aw).elim (fun ew => Or.inl (must p n d _ ew)) (fun j => Or.inr (j.symm ▸ tz))⟩ (fun r => miss (r.2.2 _ u))
  · rcases m with left | right
    · exact avoid p.1 (fun _ => Or.inl) d left ex
    · exact avoid q.1 (fun _ => Or.inr) b right ex

end TraceUnion
