import CliqueReadout
import FrozenBound
open Flat Layers Tight CoreTruss Mass
open scoped Classical
namespace OneChange
variable {V : Type} {G H : Rel V} {D : List V} {x y : V} {S Q : V → Prop}

theorem newMax (b : Sym H) (all : ∀ z, z ∈ D) (ins : Single G H x y) :
    ∃ Q, Change D G H Q ∧ MaxOn H D Q ∧ Q x ∧ Q y := by
  have xy := (ins.2.2 x y).mpr (.inr (.inl ⟨rfl,rfl⟩))
  obtain ⟨Q,c,p,q⟩ := (CliqueReadout.edge b all ins.1).mp xy
  exact ⟨Q,fun h => Bool.false_ne_true (ins.2.1.symm.trans ((h.mpr c).1 x p y q ins.1)),c,p,q⟩

def Alone (D : List V) (G H : Rel V) := ∀ S T, Change D G H S → Change D G H T → S=T

theorem commonIn (b : Sym H) (all : ∀ z, z ∈ D) (ins : Single G H x y)
    (q : MaxOn H D Q) (qx : Q x) (qy : Q y)
    (unique : ∀ T, MaxOn H D T → ¬MaxOn G D T → Q=T)
    (i : V) (u : H x i = true) (v : H y i = true) : Q i := by
    have e := q.1 x qx y qy ins.1
    have c : IsClique H (fun z => z=x ∨ z=y ∨ z=i) := by
      have := (b i x).trans u; have := (b i y).trans v; have := (b y x).trans e
      unfold IsClique; grind
    obtain ⟨T,t,l,r⟩ := CliqueReadout.extendScan b D _ c
    have m : MaxOn H D T := ⟨t,fun z _ => all z,r⟩
    have d : Change D G H T := fun f => Bool.false_ne_true (ins.2.1.symm.trans
      ((f.mpr m).1 x (l x (by simp)) y (l y (by simp)) ins.1))
    rw [unique T m (fun g => d (iff_of_true g m))]; exact l i (by simp)

theorem face (a : Sym G) (b : Sym H) (loop : ∀ i, H i i = false)
    (all : ∀ z, z ∈ D) (ins : Single G H x y) (one : Alone D G H)
    (h : Change D G H Q) (q : MaxOn H D Q) (qx : Q x) (qy : Q y) :
    ∃ P, IsClique G P ∧ (∀ i, Q i → i ≠ y → P i) ∧
      D.countP (U H x y) + 2 ≤ num D P := by
  have allIn (i) (p : U H x y i = true) : Q i := by
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp p
    exact commonIn b all ins q qx qy (fun T m n => one Q T h (fun e => n (e.mpr m))) i u v
  have c : IsClique G (fun z => Q z ∧ z ≠ y) := by
    intro i p j r ne
    have e := (ins.2.2 _ _).mp (q.1 i p.1 j r.1 ne)
    grind
  obtain ⟨P,g,l,r⟩ := CliqueReadout.extendScan a D _ c
  have m : MaxOn G D P := ⟨g,fun z _ => all z,r⟩
  have eq : MaxOn H D P := by
    apply Classical.byContradiction; intro n
    have w := one Q P h (fun f => n (f.mp m))
    rw [←w] at g
    exact Bool.false_ne_true (ins.2.1.symm.trans (g _ qx _ qy ins.1))
  have px := l x ⟨qx,ins.1⟩
  have py : ¬P y := fun t => Bool.false_ne_true (ins.2.1.symm.trans (g x px y t ins.1))
  have ext : ∃ z, P z ∧ ¬Q z := by
    apply Classical.byContradiction; intro no
    exact py (eq.2.2 y (all y) (fun z p e => q.1 y qy z
      (Classical.byContradiction fun t => no ⟨z,p,t⟩) e))
  obtain ⟨z,pz,nz⟩ := ext
  refine ⟨P,g,fun i t n => l i ⟨t,n⟩,?_⟩
  let F := fun i => U H x y i = true
  have j := strict (P:=F) (Q:=fun i => P i ∧ Q i) (all x) ⟨px,qx⟩
    (by simp [F,U,loop]) (by
      intro i _ t; have u := allIn i t
      exact ⟨l i ⟨u,by rintro rfl; simp [F,U,loop] at t⟩,u⟩)
  have k := strict (P:=fun i => P i ∧ Q i) (all z) pz (fun t => nz t.2) (fun _ _ t => t.1)
  have w : num D F = D.countP (U H x y) := by simp [num,MoonBound.inside,F,List.countP_eq_length_filter]
  omega

noncomputable def fill (P : V → Prop) : Rel V := fun i j => decide (P i ∧ P j ∧ i ≠ j)
theorem valid (nd : D.Nodup) (all : ∀ z, z ∈ D) (P : V → Prop) {k : Nat}
    (size : k+2 ≤ num D P) : Sub (fill P) (und D k (fill P)) := by
  intro i j e
  obtain ⟨u,v,h⟩ := of_decide_eq_true e
  have l := FrozenBound.minus nd P i (all i) u
  have r := FrozenBound.minus nd (fun z => P z ∧ z ≠ i) j (all j) ⟨v,Ne.symm h⟩
  have s : num D (fun z => (P z ∧ z ≠ i) ∧ z ≠ j) = D.countP (U (fill P) i j) := by
    unfold num MoonBound.inside; rw [← List.countP_eq_length_filter]
    apply List.countP_congr
    intro z _; simp [U,fill,u,v,ne_comm,and_assoc]; exact fun t _ _ => t
  exact Bool.and_eq_true_iff.mpr ⟨e,decide_eq_true (by dsimp only at r; omega)⟩

theorem reverse (a : Sym G) (ins : Single G H x y) : Single G H y x :=
  ⟨Ne.symm ins.1,(a _ _).trans ins.2.1,fun i j => by rw [ins.2.2]; grind⟩

theorem shield (a : Sym G) (loop : ∀ i, H i i = false)
    (all : ∀ z, z ∈ D) (nd : D.Nodup) (ins : Single G H x y)
    (qx : Q x) (qy : Q y)
    (belongs : ∀ z, H x z = true → H y z = true → Q z)
    (i j : V) (old : G i j = true) (t : Nat)
    (protect : t ≤ D.countP (U H x y) →
      ∃ P W, IsClique G P ∧ (∀ i, Q i → i ≠ y → P i) ∧ t+2 ≤ num D P ∧
             IsClique G W ∧ (∀ i, Q i → i ≠ x → W i) ∧ t+2 ≤ num D W) :
    InUnd D t G i j ↔ InUnd D t H i j := by
  have sub : Sub G H := fun u v p => (ins.2.2 u v).mpr (.inl p)
  constructor
  · rintro ⟨R,s,g,c,e⟩; exact ⟨R,s,fun u v p => sub u v (g u v p),c,e⟩
  rintro ⟨R,s,g,c,e⟩
  by_cases edge : R x y = true
  case neg =>
    refine ⟨R,s,?_,c,e⟩
    intro u v p
    rcases (ins.2.2 _ _).mp (g _ _ p) with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · contradiction
    exact (edge ((s _ _).trans p)).elim
  have cap := of_decide_eq_true (Bool.and_eq_true_iff.mp (uMono _ t _ _ g x y (c x y edge))).2
  obtain ⟨P,W,p,hp,sp,w,hw,sw⟩ := protect cap
  let K := fun u v => (R u v && G u v) || fill P u v || fill W u v
  have kp : Sub (fill P) K := by intro u v f; simp [K,f]
  have kw : Sub (fill W) K := by intro u v f; simp [K,f]
  have keep (u v : V) (r : R u v = true) (o : G u v = true) : K u v = true := by simp [K,r,o]
  have ks : Sym K := by
    intro u v; simp only [K,s u v,a u v,fill]; simp [and_comm,ne_comm,and_left_comm,and_assoc]
  refine ⟨K,ks,?_,?_,keep _ _ e old⟩
  · intro u v f
    simp only [K,Bool.or_eq_true,Bool.and_eq_true,fill,decide_eq_true_eq] at f
    rcases f with (⟨_,o⟩|⟨l,r,n⟩)|⟨l,r,n⟩
    · exact o
    · exact p _ l _ r n
    exact w _ l _ r n
  have safe (u v : V) (f : Q u) (l : Q v) (o : G u v = true) :
      fill P u v = true ∨ fill W u v = true := by
    have ne : u ≠ v := by rintro rfl; have := sub _ _ o; simp [loop] at this
    have no := ins.2.1; have no' := (a y x).trans no
    by_cases n : u ≠ y ∧ v ≠ y
    · exact .inl (decide_eq_true ⟨hp u f n.1,hp v l n.2,ne⟩)
    have z : u ≠ x ∧ v ≠ x := by have := ins.1; grind
    exact .inr (decide_eq_true ⟨hw u f z.1,hw v l z.2,ne⟩)
  intro u v f
  by_cases k : fill P u v = true ∨ fill W u v = true
  · rcases k with k|k
    · exact uMono _ t _ _ kp _ _ (valid nd all _ (by omega : t+2 ≤ num D P) _ _ k)
    exact uMono _ t _ _ kw _ _ (valid nd all _ (by omega : t+2 ≤ num D W) _ _ k)
  have r : R u v = true ∧ G u v = true := by simpa [K,k,not_or.mp k |>.1,not_or.mp k |>.2] using f
  refine Bool.and_eq_true_iff.mpr ⟨f,decide_eq_true (Nat.le_trans
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (c u v r.1)).2) (countMono D ?_))⟩
  have first (i j z) (o : G i j = true) (d : ¬(fill P i j = true ∨ fill W i j = true))
      (l : R i z = true) (m : R j z = true) : K i z = true := by
    apply keep i z l
    rcases (ins.2.2 i z).mp (g i z l) with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact (d (safe _ _ qx (belongs _ (sub _ _ o) (g _ _ ((s _ _).trans m))) o)).elim
    exact (d (safe _ _ qy (belongs _ (g _ _ ((s _ _).trans m)) (sub _ _ o)) o)).elim
  intro z t
  obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp t
  have d : ¬(fill P v u = true ∨ fill W v u = true) := by
    simpa [fill,and_comm,and_left_comm,and_assoc,ne_comm] using k
  exact Bool.and_eq_true_iff.mpr ⟨first _ _ _ r.2 k l m,first _ _ _ ((a _ _).trans r.2) d m l⟩

theorem frozen (a : Sym G) (b : Sym H) (loop : ∀ i, H i i = false)
    (all : ∀ z, z ∈ D) (nd : D.Nodup) (ins : Single G H x y) (one : Alone D G H)
    (i j : V) (old : G i j = true) (t : Nat) :
    InUnd D t G i j ↔ InUnd D t H i j := by
  obtain ⟨Q,h,q,qx,qy⟩ := newMax b all ins
  obtain ⟨P,p,hp,sp⟩ := face a b loop all ins one h q qx qy
  obtain ⟨W,w,hw,sw⟩ := face a b loop all (reverse a ins) one h q qy qx
  rw [show U H y x = U H x y by funext z; simp [U,Bool.and_comm]] at sw
  apply shield a loop all nd ins qx qy (commonIn b all ins q qx qy
    (fun T m n => one Q T h (fun e => n (e.mpr m)))) i j old t
  exact fun cap => ⟨P,W,p,hp,by omega,w,hw,by omega⟩

-- A single NEW maximal clique, with an arbitrary number of lost cliques.
theorem oneLevel (a : Sym G) (b : Sym H) (loop : ∀ i, H i i = false)
    (all : ∀ z, z ∈ D) (nd : D.Nodup) (ins : Single G H x y)
    (unique : ∀ S T, MaxOn H D S → ¬MaxOn G D S → MaxOn H D T → ¬MaxOn G D T → S=T)
    (i j : V) (old : G i j = true) (t : Nat) (ne : t ≠ D.countP (U H x y)) :
    InUnd D t G i j ↔ InUnd D t H i j := by
  obtain ⟨Q,h,q,qx,qy⟩ := newMax b all ins
  have belongs := commonIn b all ins q qx qy (fun T => unique Q T q (fun f => h (iff_of_true f q)))
  apply shield a loop all nd ins qx qy belongs i j old t
  intro cap
  have inside (u v : V) (l : Q u) (r : Q v) (e : Single G H u v) :
      IsClique G (fun i => Q i ∧ i ≠ v) ∧ t+2 ≤ num D (fun i => Q i ∧ i ≠ v) := by
    constructor
    · intro i p j g d
      have := (e.2.2 _ _).mp (q.1 i p.1 j g.1 d)
      grind
    have s := FrozenBound.minus nd Q v (all v) r
    have f := FrozenBound.minus nd (fun i => Q i ∧ i ≠ v) u (all u) ⟨l,e.1⟩
    have w : num D (fun i => U H x y i = true) = D.countP (U H x y) := by
      simp [num,MoonBound.inside,List.countP_eq_length_filter]
    have z : num D (fun i => U H x y i = true) ≤ num D (fun i => (Q i ∧ i ≠ v) ∧ i ≠ u) := by
      apply mono
      intro i _ p
      obtain ⟨g,k⟩ := Bool.and_eq_true_iff.mp p
      have a' : i ≠ x := by rintro rfl; simp [loop] at g
      have b' : i ≠ y := by rintro rfl; simp [loop] at k
      have weak (d : V) (v' : d=x ∨ d=y) : i ≠ d := by grind
      have d := (ins.2.2 u v).mp ((e.2.2 u v).mpr (.inr (.inl ⟨rfl,rfl⟩)))
      have := e.2.1
      exact ⟨⟨belongs i g k,weak v (by grind)⟩,weak u (by grind)⟩
    dsimp only at f; omega
  have p := inside x y qx qy ins
  have w := inside y x qy qx (reverse a ins)
  exact ⟨_,_,p.1,fun _ a b => ⟨a,b⟩,p.2,w.1,fun _ a b => ⟨a,b⟩,w.2⟩

#print axioms frozen
#print axioms oneLevel
end OneChange
