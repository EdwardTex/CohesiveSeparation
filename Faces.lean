import CascadeCore
open Flat Layers CoreTruss Tight
open scoped Classical
namespace Faces
variable {V : Type} {D : List V} {G H : Rel V} {Q S : V → Prop} {x y : V}
def face (Q : V → Prop) (i : V) := fun v => Q v ∧ v ≠ i
theorem notmax (m : MaxOn H D Q) (a : Q x) : ¬MaxOn H D (face Q x) := by
  intro k
  exact (k.2.2 x (m.2.1 x a) (fun i t n => m.1 x a i t.1 n)).2 rfl

theorem only (b : Sym H) (all : ∀ i, i ∈ D) (ins : Single G H x y)
    (m : MaxOn H D Q) (qx : Q x) (qy : Q y)
    (com : ∀ i, H x i = true → H y i = true → Q i) (S : V → Prop) :
    (MaxOn H D S ∧ ¬MaxOn G D S ↔ S=Q) ∧
    (MaxOn G D S ∧ ¬MaxOn H D S ↔ MaxOn G D S ∧ (S=face Q x ∨ S=face Q y)) := by
  have sub : Sub G H := fun i j e => (ins.2.2 i j).mpr (.inl e)
  have new (T : V → Prop) (n : MaxOn H D T) (o : ¬MaxOn G D T) : T=Q := by
    have c : T x ∧ T y := by
      apply Classical.byContradiction; intro p
      apply o
      refine ⟨?_,n.2.1,fun i t g => n.2.2 i t (fun j u l => sub _ _ (g j u l))⟩
      intro i t j u l
      rcases (ins.2.2 _ _).mp (n.1 i t j u l) with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e
      · exact (p ⟨t,u⟩).elim
      exact (p ⟨u,t⟩).elim
    have h (v) (t : T v) : Q v := by
      by_cases e : x=v
      · exact e ▸ qx
      by_cases g : y=v
      · exact g ▸ qy
      exact com _ (n.1 _ c.1 _ t e) (n.1 _ c.2 _ t g)
    exact funext fun i => propext ⟨h i, fun p => n.2.2 i (all i) (fun j q l => m.1 i p j (h j q) l)⟩
  refine ⟨⟨fun p => new _ p.1 p.2,?_⟩,?_,?_⟩
  · rintro rfl
    exact ⟨m,fun n => Bool.false_ne_true (ins.2.1.symm.trans (n.1 _ qx _ qy ins.1))⟩
  · rintro ⟨c,f⟩
    obtain ⟨T,t,l,r⟩ := CliqueReadout.extendScan b D S (fun i u j v h => sub _ _ (c.1 i u j v h))
    have mh : MaxOn H D T := ⟨t,fun i _ => all i,r⟩
    have no : ¬MaxOn G D T := by
      intro g
      have e : S=T := funext fun i => propext ⟨l i, fun p =>
        c.2.2 i (all i) (fun j q n => g.1 i p j (l j q) n)⟩
      exact f (e.symm ▸ mh)
    have eq := new T mh no
    subst T
    have fix (i j : V) (p : ¬S i) (e : (i=x ∧ j=y) ∨ (i=y ∧ j=x)) : S=face Q i := by
      funext v; apply propext
      refine ⟨fun t => ⟨l v t,by rintro rfl; contradiction⟩,fun h => c.2.2 v (all v) ?_⟩
      intro u t n
      have := (ins.2.2 v u).mp (m.1 v h.1 u (l u t) n)
      unfold face at h; grind
    refine ⟨c,?_⟩
    by_cases p : S x
    · exact .inr (fix y x (fun q => Bool.false_ne_true (ins.2.1.symm.trans
        (c.1 x p y q ins.1))) (.inr ⟨rfl,rfl⟩))
    exact .inl (fix x y p (.inl ⟨rfl,rfl⟩))
  rintro ⟨p,rfl|rfl⟩
  · exact ⟨p,notmax m qx⟩
  exact ⟨p,notmax m qy⟩

theorem oneCore (m : Nat) (h : 1 ≤ m) :
    ∃ Q, ∀ S, Change (vs m) (net false) (net true) S ↔ S=Q := by
  let i : V m := (false,0)
  let j : V m := (true,0)
  let Q := fun v => v=i ∨ v=j
  have c : MaxOn (net true) (vs m) Q := by
    refine ⟨?_,fun v _ => (enum m).2.1 v,?_⟩
    · rintro a (rfl|rfl) b (rfl|rfl) ne <;> first | contradiction | rfl
    intro v _ t
    by_cases l : v=i
    · exact .inl l
    by_cases r : v=j
    · exact .inr r
    have e := t i (.inl rfl) l; have f := t j (.inr rfl) r
    cases w : v.1 <;> simp [net,i,j,w] at e f
  have co (v) (p : net true i v = true) (q : net true j v = true) : Q v := by
    cases w : v.1 <;> simp [net,i,j,w] at p q
  have ex (a b : V m) (t : a.1 ≠ b.1) (q : (fun v => v=a ∨ v=b) = Q) :
      ¬MaxOn (net false) (vs m) (face Q a) := by
    intro g
    let v : V m := (a.1,⟨1,by omega⟩)
    have e := g.2.2 v ((enum m).2.1 _) (by
      intro u p _
      have n : u=b := by rw [←q] at p; exact p.1.resolve_left p.2
      subst u; simp [net,v,show (a.1 != b.1)=true by simpa using t,show (⟨1,by omega⟩ : Fin (m+1)) ≠ 0 by
        intro e; have := congrArg Fin.val e; simp at this])
    have z : v=b := by rw [←q] at e; exact e.1.resolve_left e.2
    have f := congrArg Prod.fst z; exact t f
  have l := ex i j (by simp [i,j]) rfl
  have r := ex j i (by simp [i,j]) (by funext v; simp [Q,or_comm])
  refine ⟨Q,fun S => ?_⟩
  obtain ⟨p,q⟩ := only (CoreTruss.sym true) (enum m).2.1 (single m) c (.inl rfl) (.inr rfl) co S
  change ¬(MaxOn (net false) (vs m) S ↔ MaxOn (net true) (vs m) S) ↔ S=Q
  grind
#print axioms oneCore
end Faces
