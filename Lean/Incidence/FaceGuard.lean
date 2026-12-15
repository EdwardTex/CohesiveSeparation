import Incidence

/- A rank order on witnesses bounds all levels, even when some objects
   have unbounded input degree. Protecting old endpoints of the new
   witnesses up to that bound then suffices for complete freezing. -/
namespace FaceGuard
open Incidence Cone
variable {A W : Type} {G H : Graph A W} {K k : Nat} {x : A} {w : W}

def order (H : Graph A W) (K : Nat) (rank : W → Nat) :=
  ∀ w, H.wit w → ∃ x, H.edge x w ∧
    ¬Many (K+1) (fun v => H.wit v ∧ H.edge x v ∧ rank w ≤ rank v)

theorem low {x : A} {w : W} {rank : W → Nat} (h : order H K rank)
    (a : usable H (live H k) x w) : k ≤ K := by
  apply Nat.le_of_not_gt
  intro n
  obtain ⟨y,t,b⟩ := h w a.1
  apply b
  apply BlockTools.weaken n
  apply BlockTools.mono _ (greatest y (a.2.2 y t)).2
  intro v g
  refine ⟨g.1,g.2.1,Nat.le_of_not_gt ?_⟩
  intro smaller
  exact (Nat.not_le_of_gt n) (low h g)
termination_by rank w

theorem ceiling {rank : W → Nat} (h : order H K rank) (f : live H k x) : k ≤ K := by
  by_cases z : k = 0
  · omega
  obtain ⟨_,p,_⟩ := (greatest _ f).2
  exact low h (p ⟨0,by omega⟩)

theorem descend (le : k ≤ K) (a : live G K x) : live G k x := by
  obtain ⟨S,p,b⟩ := a
  exact ⟨S,fun i u => ⟨(p i u).1,BlockTools.weaken le (p i u).2⟩,b⟩

theorem freeze {rank : W → Nat} (e : Extends G H) (o : order H K rank)
    (guard : ∀ i v, G.obj i → H.wit v → ¬G.wit v → H.edge i v → live G K i)
    (old : G.obj x) : live H k x ↔ live G k x := by
  refine ⟨fun p => Classical.byContradiction fun n => ?_,lift e⟩
  obtain ⟨i,v,m,b,t,g⟩ := (boundary e).mp ⟨x,old,p,n⟩
  exact b (descend (low o g) (guard i v m g.1 t g.2.1))

/- The three types of logical objects are pairs from the three parts
    of a triangle. A physical edge means sharing an enabled triangle. -/
section Pairs
variable {U V Z : Type}
def xy_yz (T : U → V → Z → Prop) (a : U × V) (b : V × Z) :=
  a.2 = b.1 ∧ T a.1 a.2 b.2
def yz_zx (T : U → V → Z → Prop) (b : V × Z) (c : Z × U) :=
  b.2 = c.1 ∧ T c.2 b.1 b.2
def zx_xy (T : U → V → Z → Prop) (c : Z × U) (a : U × V) :=
  c.2 = a.1 ∧ T a.1 a.2 c.1

def physical (T : U → V → Z → Prop) (a : U × V) (b : V × Z) (c : Z × U) :=
  xy_yz T a b ∧ yz_zx T b c ∧ zx_xy T c a

theorem triangle (T : U → V → Z → Prop) (a : U × V) (b : V × Z) (c : Z × U) :
    physical T a b c ↔
      ∃ u v z, T u v z ∧ a = (u,v) ∧ b = (v,z) ∧ c = (z,u) := by
  constructor
  · rintro ⟨⟨i,m⟩,⟨j,_⟩,l,_⟩
    exact ⟨a.1,a.2,b.2,m,rfl,Prod.ext i.symm rfl,Prod.ext j.symm l⟩
  rintro ⟨u,v,z,m,rfl,rfl,rfl⟩
  exact ⟨⟨rfl,m⟩,⟨rfl,m⟩,rfl,m⟩

/-- Even if the other two edge types have already been supplied, each
    new edge in the first pair of parts has a unique possible completion. -/
theorem unique {T : U → V → Z → Prop} {a : U × V} {b : V × Z} {c d : Z × U}
    (p : physical T a b c) (q : physical T a b d) : c = d :=
  Prod.ext (p.2.1.1.symm.trans q.2.1.1) (p.2.2.1.trans q.2.2.1.symm)

end Pairs
end FaceGuard
