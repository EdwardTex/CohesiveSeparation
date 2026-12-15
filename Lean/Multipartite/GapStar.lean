import PartGap

/- Restrict the exterior link to one vertex star. The restricted
   family keeps the vertex itself. No assumption of pairwise closure. -/
namespace GapStar
open DeltaFamily FaceCount Mass PartFaces PartGap
variable {V I : Type} {P : Family V} {D : List V} {c : V → I}
  {a h : Nat} {X Y W F : SetOf V} {v : V}

def star (P : Family V) (v : V) (X : SetOf V) := P (put X v)

theorem facets (her : hereditary P) :
    maximal (star P v) F ↔ maximal P F ∧ F v := by
  constructor
  · rintro ⟨p,g⟩
    have z : F v := g (put F v) (her _ _
      (fun _ q => q.elim id (fun e => .inr e)) p) (fun _ h => .inl h) _ (.inr rfl)
    exact ⟨⟨her _ _ (fun _ h => .inl h) p,fun T t i => g T
      (her _ _ (fun _ q => q.elim id (fun e => e.symm ▸ i _ z)) t) i⟩,z⟩
  rintro ⟨m,z⟩
  exact ⟨her _ _ (fun _ p => p.elim id (fun e => e.symm ▸ z)) m.1,
    fun T t => m.2 T (her _ _ (fun _ p => .inl p) t)⟩

def viable (P : Family V) (D : List V) (a h : Nat) (c : V → I) :=
  ∃ X, live P D a h c X

theorem project (d : Ground D) (her : hereditary P)
    (l : live P D (a+1) h c Y) (m : Y v)
    (i : sub X Y) (n : num D X = a) :
    live (star P v) D a h c X := by
  let S := fun T => num D T = a ∧ ∃ U, live P D (a+1) h c U ∧ U v ∧ sub T U
  refine ⟨S,?_,n,Y,l,m,i⟩
  rintro T ⟨t,U,u,z,p⟩
  have j : sub (put T v) U := fun _ k => k.elim (p _) (fun e => e.symm ▸ z)
  refine ⟨⟨her _ _ j (Keyed.greatest _ u).1.1,t⟩,fun J lim => ?_⟩
  change J.length ≤ h at lim
  obtain ⟨W,b,q,g,s,f⟩ := ask u lim
  obtain ⟨Z,o,y,k,w⟩ := collect d (comp p b) J s
  obtain ⟨R,i',r',n'⟩ := fill d y (r:=a+h) (by omega) (by omega)
  have ws : shows c R J := fun k l => (w k l).elim fun y j => ⟨y,i' _ j.1,j.2⟩
  have wv := b _ z
  have subW : sub (put R v) W := fun _ l => l.elim (r' _) (fun e => e.symm ▸ wv)
  refine Part.one (v:=R) ⟨R,⟨comp o i',ws,n',rfl,her _ _ subW q⟩,?_⟩
  rintro A ⟨an,ar⟩
  change num D A = a at an
  have le : num D (put A v) ≤ a+1 := by
    have pr := Mass.union D (P:=put A v) (Q:=A) (R:=fun z => z=v) (fun _ _ x => x)
    have sr := Mass.solo (P:=fun z => z=v) d.nd (x:=v) (fun _ _ x => x)
    omega
  obtain ⟨B,ab,bw,bn⟩ := fill d (A:=put A v) (B:=W)
    (fun _ e => e.elim (comp ar r' _) (fun u => u.symm ▸ wv)) le (by omega)
  exact ⟨an,B,f B bn bw,ab _ (.inr rfl),fun _ g => ab _ (.inl g)⟩

def minimal (P : Family V) (D : List V) (a h : Nat) (c : V → I) :=
  ∀ v, viable (star P v) D a h c → ∀ F, maximal P F → F v

theorem zero (D : List V) : num D (fun _ => False) = 0 := by
  induction D with
  | nil => rfl
  | cons x l ih => simp [num,MoonBound.inside] at ih ⊢

theorem strict (d : Ground D) (her : hereditary P) (pos : 0 < h)
    (short : ¬full c F) (m : maximal P F) (opt : minimal P D a h c) :
    ¬viable P D (a+1) h c := by
  rintro ⟨X,l⟩
  obtain ⟨i,b⟩ := Classical.not_forall.mp short
  obtain ⟨U,_,_,w,s,g⟩ := ask l (J:=[i]) pos
  obtain ⟨v,u,k⟩ := s i (by simp)
  have one : num D (fun y => y = v) ≤ a+1 :=
    Nat.le_trans (Mass.solo d.nd (x:=v) (fun _ _ j => j)) (by omega)
  obtain ⟨Y,j,y,n⟩ := fill d (A:=fun y => y = v) (B:=U) (fun _ p => p.symm ▸ u) one (by omega)
  obtain ⟨T,_,t,tn⟩ := fill d (A:=fun _ => False) (B:=Y) (fun _ u => False.elim u) (r:=a) (by rw [zero]; omega) (by omega)
  exact b ⟨v,opt v ⟨T,project d her (g _ n y) (j _ rfl) t tn⟩ F m,k⟩

/-- A port is an (a+1)-subset of a possible (a+h)-witness. -/
def port (P : Family V) (D : List V) (a h : Nat) (c : V → I) (X : SetOf V) :=
  num D X = a+1 ∧ ∃ W, active P D a h c W ∧ sub X W

theorem deficit (d : Ground D) (her : hereditary P) (pos : 0 < h)
    (short : ¬full c F) (m : maximal P F) (opt : minimal P D a h c)
    (ok : viable P D a h c) :
    ∃ X J, port P D a h c X ∧ List.length J ≤ h ∧
      ¬∃ W, sub X W ∧ P W ∧ num D W = a+1+h ∧ shows c W J ∧
        ∀ Y, num D Y = a+1 → sub Y W → port P D a h c Y := by
  apply Classical.byContradiction
  intro no
  apply strict d her pos short m opt
  obtain ⟨A,l⟩ := ok
  obtain ⟨W,_,p,w,_,f⟩ := ask l (J:=[]) (Nat.zero_le _)
  have z : num D (fun _ : V => False) ≤ a+1 := by
    rw [zero]; omega
  obtain ⟨X,_,i,n⟩ := fill d (A:=fun _ => False) (B:=W) (fun _ u => False.elim u) z (by omega)
  refine ⟨X,port P D a h c,?_,n,W,⟨p,w,f⟩,i⟩
  intro Y y
  obtain ⟨Z,g,b⟩ := y.2
  refine ⟨⟨her _ _ b g.1,y.1⟩,fun J lim => ?_⟩
  obtain ⟨R,j,q,r,s,t⟩ := Classical.byContradiction (fun bad => no ⟨Y,J,y,lim,bad⟩)
  exact Part.one (v:=R) ⟨R,⟨j,s,r,rfl,q⟩,fun _ u => t _ u.1 u.2⟩

end GapStar
