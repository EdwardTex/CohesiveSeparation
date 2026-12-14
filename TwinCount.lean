import Cubic
open Pivot FivePoint MoonBound Mass RigidMIS FrozenBound PathBound Heavy Cubic
open scoped Classical
namespace TwinCount
variable {V : Type} {A B : Graph V} {D : List V} {L : Family V} {x y z w u v : V}

structure Twin (D : List V) (B : Graph V) (x y z w u v : V) : Prop where
  sub : [x,y,z,w,u,v] ⊆ D
  nd : [x,y,z,w,u,v].Nodup
  xy : B x y
  xz : B x z
  xw : B x w
  zw : B z w
  yu : B y u
  yv : B y v
  uv : B u v
  rx : Row D B x [x,y,z,w]
  ry : Row D B y [y,x,u,v]

def Ext (D : List V) (B : Graph V) (W : List V) (i : V) :=
  ∃ k ∈ D, k ∉ W ∧ B i k

def Both (i j : V) (S : V → Prop) := S i ∧ S j
def Only (i j k : V) (S : V → Prop) := S i ∧ ¬ S j ∧ ¬ S k
noncomputable def both (L : Family V) (i j : V) := num L (Both i j)
noncomputable def only (L : Family V) (i j k : V) := num L (Only i j k)

theorem mult (b : Simple B) (f : IsFam B D L)
    (p : Twin D B x y z w u v) :
    L.length ≤ both L x u + both L x v + both L y z + both L y w +
      both L z u + both L z v + both L w u + both L w v + only L y z w + only L x u v := by
  have mx : x ∈ D := p.sub (by simp)
  have my : y ∈ D := p.sub (by simp)
  have t (S) (m : S ∈ L) :
      ((((((((Both x u S ∨ Both x v S) ∨ Both y z S) ∨ Both y w S) ∨ Both z u S) ∨
        Both z v S) ∨ Both w u S) ∨ Both w v S) ∨ Only y z w S) ∨ Only x u v S := by
    have g (i) (mi : i ∈ D) (j k l) (r : Row D B i [i,j,k,l]) :
        S i ∨ S j ∨ S k ∨ S l := by
      obtain ⟨o,a,e,h⟩ := hit b f mi m
      have := (r _ a).mp e; simp at this; grind
    have q := g x mx _ _ _ p.rx
    have r := g y my _ _ _ p.ry
    unfold Both Only; grind
  let F := fun S : V → Prop => ((((((((Both x u S ∨ Both x v S) ∨ Both y z S) ∨ Both y w S) ∨
        Both z u S) ∨ Both z v S) ∨ Both w u S) ∨ Both w v S) ∨ Only y z w S) ∨ Only x u v S
  rw [← fullMass L (P:=F) t]
  unfold F both only
  repeat first | exact Nat.le_refl _ | refine Nat.le_trans (union L (fun _ _ h => h)) (Nat.add_le_add ?_ (Nat.le_refl _))

theorem forbid (f : IsFam B D L) (e : B x y) : both L x y = 0 := by
  exact List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (by
    intro S m
    obtain ⟨u,t,v⟩ := mem.mp m
    exact (f.2 S u).2.1 _ _ t v e))

def Box (D : List V) (B : Graph V) (L : Family V) (W : List V) (i j : V) :=
  both L i j ≤ g (D.length-6) ∧
    (Ext D B W i ∨ Ext D B W j → both L i j ≤ g (D.length-7))

theorem boxes (b : Simple B) (f : IsFam B D L) (p : Twin D B x y z w u v)
    (i j : V) (l : i=x ∨ i=z ∨ i=w) (r : j=y ∨ j=u ∨ j=v) :
    Box D B L [x,y,z,w,u,v] i j := by
  let W := [x,y,z,w,u,v]
  have c (S) (m : S ∈ L) (q : Both i j S) (T) (n : T ∈ L) (h : Both i j T) :
      ∀ k ∈ W, S k ↔ T k := by
    have eq (k : V) (a : Near B i k ∨ Near B j k) : S k ↔ T k :=
      a.elim (fun e => (sel f m q.1 e).trans (sel f n h.1 e).symm)
        (fun e => (sel f m q.2 e).trans (sel f n h.2 e).symm)
    intro k d; apply eq
    simp [W] at d
    have a := p.xz; have a' := b.sym _ _ a
    have c := p.xw; have c' := b.sym _ _ c
    have e := p.zw; have e' := b.sym _ _ e
    have g := p.yu; have g' := b.sym _ _ g
    have o := p.yv; have o' := b.sym _ _ o
    have s := p.uv; have s' := b.sym _ _ s
    unfold Near; grind
  refine ⟨fixedList b f _ _ p.nd p.sub c,?_⟩
  intro a
  obtain ⟨k,m,d,e⟩ : ∃ k ∈ D, k ∉ W ∧ (B i k ∨ B j k) := by
    rcases a with ⟨k,m,d,e⟩|⟨k,m,d,e⟩
    · exact ⟨k,m,d,.inl e⟩
    exact ⟨k,m,d,.inr e⟩
  apply fixedList b f (Both i j) (k::W) (List.nodup_cons.mpr ⟨d,p.nd⟩)
    (List.cons_subset.mpr ⟨m,p.sub⟩)
  intro S l q T n h
  have no (R) (t : R ∈ L) (s : Both i j R) : ¬R k := fun w =>
    e.elim ((f.2 _ t).2.1 _ _ s.1 w) ((f.2 _ t).2.1 _ _ s.2 w)
  exact List.forall_mem_cons.mpr ⟨iff_of_false (no _ l q) (no _ n h),c _ l q _ n h⟩

theorem rev (L : Family V) (i j : V) : both L i j = both L j i := by
  unfold both; rw [show Both i j = Both j i by funext S; simp [Both,and_comm]]

theorem sum6 (b : Simple B) (f : IsFam B D L) (p : Twin D B x y z w u v)
    (l : only L y z w = 0) (r : only L x u v = 0) :
    L.length ≤ 8*g (D.length-6) ∧
    (B z u ∨ B z v ∨ B w u ∨ B w v → L.length ≤ 7*g (D.length-6)) := by
  have t := mult b f p
  rw [rev L y z,rev L y w] at t
  have i := (boxes b f p x u (by simp) (by simp)).1
  have j := (boxes b f p x v (by simp) (by simp)).1
  have k := (boxes b f p z y (by simp) (by simp)).1
  have o := (boxes b f p w y (by simp) (by simp)).1
  have a := (boxes b f p z u (by simp) (by simp)).1
  have c := (boxes b f p z v (by simp) (by simp)).1
  have d := (boxes b f p w u (by simp) (by simp)).1
  have e := (boxes b f p w v (by simp) (by simp)).1
  refine ⟨by omega,?_⟩
  rintro (q|q|q|q) <;> have := forbid f q <;> omega
