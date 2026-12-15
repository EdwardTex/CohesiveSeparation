import FaceBinomial

namespace FacePack
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {H C : Family V} {U X : SetOf V}
  {d q a k u b j : Nat} {x : V}

def fiber (H : Family V) (Y : SetOf V) := fun T => H T ∧ sub Y T

/-- The missing rows form a packing of d-sets with multiplicity u. -/
structure Packing (D : List V) (Ω : List (SetOf V)) (U : SetOf V)
    (H : Family V) (d q a u : Nat) : Prop where
  n : num D U=d+q+a
  level : sub H (layer D U (d+q))
  bound : ∀ Y, layer D U d Y → num Ω (fiber H Y) ≤ u

theorem fibers (g : Ground D) (o : Ground Ω)
    (n : num D U=d+q+a) (i : sub C (layer D U (d+q))) (l : layer D U d X) :
    num Ω (fiber C X) + num Ω (fiber (rest (layer D U (d+q)) C) X) = bin (q+a) q := by
  have eq := FaceMass.eq o (FaceComplete.extensions g (q:=q) l.1 l.2)
  rw [n,show d+q+a-d=q+a by omega] at eq
  have r : sub (fiber C X) (fiber (layer D U (d+q)) X) := fun _ t => ⟨i _ t.1,t.2⟩
  have z : rest (fiber (layer D U (d+q)) X) (fiber C X) =
      fiber (rest (layer D U (d+q)) C) X :=
    antisym (fun _ t => ⟨⟨t.1.1,fun e => t.2 ⟨e,t.1.2⟩⟩,t.1.2⟩)
      (fun _ t => ⟨⟨t.1.1,t.2⟩,fun e => t.1.2 e.1⟩)
  rw [← z,← splitSize Ω r]
  exact eq

theorem atMin (o : Ground Ω) (s : Node D C (nil V) d q k)
    (h : bin (q+a-1) q < k) (e : k+u=bin (q+a) q) (n : num D (used C)=d+q+a) :
    Packing D Ω (used C) (rest (layer D (used C) (d+q)) C) d q a u := by
  refine ⟨n,fun _ t => t.1,?_⟩
  intro X l
  have p := s.sup.rows X (FaceSpread.dense s h n l.1 (by rw [l.2]; omega)) (by rw [l.2]; omega)
  have v : k ≤ num Ω (fiber C X) := (many o).mp p
  have z := fibers s.sup.g o n (FaceSpread.rows s) l
  omega

def lift (x : V) (H : Family V) := fun W => ∃ T, H T ∧ put T x=W

theorem enlarge (g : Ground D) (o : Ground Ω) (t : Packing D Ω U H d q a u) (n : ¬U x) :
    Packing D Ω (put U x) (lift x H) (d+1) q a u ∧ num Ω H ≤ num Ω (lift x H) := by
  have back (T) (p : H T) : drop (put T x) x=T :=
    antisym (fun _ j => j.1.resolve_right j.2)
      (fun _ j => ⟨.inl j,fun e => n (e ▸ (t.level _ p).1 _ j)⟩)
  refine ⟨⟨by rw [plus g _ n,t.n]; omega,?_,?_⟩,?_⟩
  · rintro _ ⟨T,p,rfl⟩
    have i := t.level _ p
    exact ⟨fun _ j => j.imp_left (i.1 _),by rw [plus g _ (fun a => n (i.1 _ a)),i.2]; omega⟩
  · rintro Y ⟨r,z⟩
    have e : d ≤ num D (drop Y x) := by
      by_cases l : Y x
      · have := FaceRows.minus g l
        omega
      have b : drop Y x=Y := antisym (fun _ j => j.1) (fun _ j => ⟨j,fun f => l (f ▸ j)⟩)
      rw [b]; omega
    obtain ⟨Z,_,i,m⟩ := fill g (r:=d) (A:=nil _) (B:=drop Y x) (fun _ t => t.elim)
      (by rw [FaceBlocks.zero]; omega) e
    have j := t.bound Z ⟨fun _ a => (r _ (i _ a).1).resolve_right (i _ a).2,m⟩
    apply Nat.le_trans _ j
    apply (many o).mp
    apply mapMany (fun W T => put T x=W) _ (fun _ _ _ p q => p.symm.trans q)
      (enumerate o (fiber (lift x H) Y))
    rintro _ ⟨⟨T,p,rfl⟩,v⟩
    exact ⟨T,⟨p,fun _ a => (v _ (i _ a).1).resolve_right (i _ a).2⟩,rfl⟩
  apply (many o).mp
  apply mapMany (fun T W => H T ∧ put T x=W) _ _ (enumerate o H)
  · exact fun _ p => ⟨_,⟨_,p,rfl⟩,p,rfl⟩
  rintro A B _ ⟨p,rfl⟩ ⟨v,j⟩
  exact (back _ p).symm.trans ((congrArg (fun T => drop T x) j.symm).trans (back _ v))

theorem build (g : Ground D) (o : Ground Ω) (t : Packing D Ω U H d q a u)
    (e : k+u=bin (q+a) q) (hk : 1 ≤ k) (w : Nat) (hw : d+q+1 ≤ w) :
    FaceBlocks.Build w (d+q) (bin (d+q+a) (d+q)-num Ω H)
      (fun i => if i=d then k else 0) := by
  let C := rest (layer D U (d+q)) H
  let R := MoonBound.inside Ω C
  have mem (W) : W ∈ R ↔ C W := ⟨fun i => (Mass.mem.mp i).2,fun p => Mass.mem.mpr ⟨o.all _,p⟩⟩
  have deg (X) (l : layer D U d X) : Many k (fiber C X) := by
    have z := fibers g o t.n t.level l
    have h := t.bound X l
    apply (many o).mpr
    change k ≤ num Ω (fiber (rest (layer D U (d+q)) H) X)
    omega
  have z := splitSize Ω t.level
  rw [cells g o,t.n] at z
  obtain ⟨X,_,i,r⟩ := fill g (A:=nil _) (B:=U) (r:=d) (fun _ t => t.elim)
    (by rw [FaceBlocks.zero]; omega) (by rw [t.n]; omega)
  obtain ⟨f,p,_⟩ := deg X ⟨i,r⟩
  refine ⟨_,D,R,?_,g,⟨_,(mem _).mpr (p ⟨0,hk⟩).1⟩,fun _ i => ((mem _).mp i).1.2,?_,?_⟩
  · change num Ω (rest (layer D U (d+q)) H) ≤ _
    omega
  · intro Y bad
    by_cases l : num D Y ≤ w
    · exact ⟨Y,l,reflSub _,bad⟩
    obtain ⟨Z,_,b,n⟩ := fill g (A:=nil _) (B:=Y) (r:=d+q+1) (fun _ i => i.elim)
      (by rw [FaceBlocks.zero]; omega) (by omega)
    refine ⟨Z,by omega,b,?_⟩
    rintro ⟨T,j,u⟩
    have := ((mem _).mp j).1.2
    have := Mass.mono D (fun x _ => u x)
    omega
  rintro Y ⟨T,l,i⟩
  split
  next y =>
    exact BlockTools.mono (fun _ a => ⟨(mem _).mpr a.1,a.2⟩)
      (deg Y ⟨comp i ((mem _).mp l).1.1,y⟩)
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
end FacePack
