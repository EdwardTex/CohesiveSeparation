import FaceAdjoin

namespace FaceInsert
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Incidence Cone
open FaceThin FaceAdjoin
open FaceBlocks (nil left right ground)
open FaceMass (many)
open Mass (num)
variable {V : Type} {D : List V} {P C : Family V} {X E : SetOf V}
  {b r s k u : Nat} {i : Fin b} {H : Family (V ⊕ Fin b)}

def liftRows (C : Family V) (b : Nat) : Family (V ⊕ Fin b) :=
  fun W => ∃ T i, C T ∧ W=mark T i

theorem choices (hu : 0 < u) (h : Many u (above C X)) (b : Nat) :
    Many (b*u) (above (liftRows C b) (bare X b)) := by
  let Q := fun (i : Fin b) (W : SetOf (V ⊕ Fin b)) => ∃ T, above C X T ∧ W=mark T i
  have m (i : Fin b) : Many u (Q i) := by
    apply mapMany (fun T W => W=mark T i) _ (fun _ _ _ a e => (inj (a.symm.trans e)).1) h
    exact fun _ p => ⟨_,⟨_,p,rfl⟩,rfl⟩
  apply BlockTools.mono _ (multiply hu m (by
    rintro i j W ⟨_,_,a⟩ ⟨_,_,e⟩
    exact (inj (a.symm.trans e)).2))
  rintro W ⟨i,T,t,rfl⟩
  exact ⟨⟨_,_,t.1,rfl⟩,bareSub.mpr t.2⟩

theorem promoteRows (a : Rows D P C r s k) (hu : 0 < u) (le : k ≤ b*u)
    (more : ∀ Y, num D Y=r+1 → occurs C Y → Many u (above C Y)) :
    Rows (domain D b) (join P b) (liftRows C b) (r+1) (s+1) k := by
  constructor
  · rintro _ ⟨T,i,t,rfl⟩
    exact ⟨marked.mpr (a.top _ t).1,by rw [marks,(a.top _ t).2]⟩
  rintro Y y ⟨_,⟨T,i,t,rfl⟩,v⟩
  have j : sub (left Y) T := fun x => v (.inl x)
  by_cases e : ∃ i, right Y i
  · obtain ⟨l,p⟩ := e
    have h : slot (right Y) := fun x z m n =>
      (show x=i from v (.inr x) m).trans (show z=i from v (.inr z) n).symm
    rw [unique h p] at y ⊢
    rw [marks] at y
    apply mapMany (fun W Z => Z=mark W l) _ (fun _ _ _ a e => (inj (a.symm.trans e)).1)
      (a.pay _ (Nat.succ.inj y) ⟨_,t,j⟩)
    rintro W ⟨w,z⟩
    exact ⟨_,⟨⟨_,_,w,rfl⟩,through.mpr ⟨z,rfl⟩⟩,rfl⟩
  rw [empty e] at y ⊢
  rw [blanks] at y
  exact BlockTools.weaken le (choices hu (more _ y ⟨_,t,j⟩) _)

/-- Fixing a class choice prevents witnesses in other fibers from
    subsidizing any row, even in a cyclic greatest fixed point. -/
theorem slice (h : hereditary P)
    (small : ∀ Z, H Z → right Z i → join P b Z)
    (t : active H (domain D b) (r+1) (s+1) k (mark X i)) :
    active P D r s k X := by
  let R := fun W => active H (domain D b) (r+1) (s+1) k (mark W i)
  apply greatestRows h (C:=R) _ X t
  constructor
  · intro W w
    exact ⟨marked.mp (small _ w.1 rfl),Nat.succ.inj ((marks D W i).symm.trans w.2.1)⟩
  rintro Y n ⟨W,w,l⟩
  have y := w.2.2 (mark Y i) (by rw [marks,n]) (through.mpr ⟨l,rfl⟩)
  apply mapMany (fun Z U => Z=mark U i) _ (fun _ _ _ a v => a.trans v.symm) (extensions y)
  rintro Z ⟨v,z⟩
  have p := through.mp v
  have e := unique (small Z z.1 p.2).2 p.2
  exact ⟨left Z,⟨e ▸ z,p.1⟩,e⟩

theorem back (h : hereditary P) (hk : 0 < k)
    (t : live (faces (old (join P b) (mark E i)) (domain D b) (r+1) (s+1)) k (mark X i)) :
    live (faces (old P E) D r s) k X := by
  have o : hereditary (old P E) := fun _ _ v p => ⟨h _ _ v p.1,fun t => p.2 (comp t v)⟩
  have f := (greatest _ t).1.2
  rw [marks] at f
  obtain ⟨F,u,_⟩ := extensions t
  let Y := F ⟨0,hk⟩
  obtain ⟨j,a⟩ := u ⟨0,hk⟩
  have e : Y=mark (left Y) i := unique a.1.1.2 (through.mp j).2
  have q := slice (i:=i) o (H:=old (join P b) (mark E i)) (by
    intro Z p v; exact ⟨⟨p.1.1,fun r => p.2 (through.mpr ⟨r,v⟩)⟩,p.1.2⟩)
    (X:=left Y) (D:=D) (r:=r) (s:=s) (k:=k) (e ▸ a)
  exact q.2.2 X (Nat.succ.inj f) (through.mp j).1

theorem budget {i : Fin b} {Q : Family V} (z : ¬Many (u+1) Q)
    (a : Many k (fun Y => ∃ T j, Q T ∧ j ≠ i ∧ Y=mark T j)) :
    k ≤ (b-1)*u := by
  obtain ⟨L,l,t⟩ := shortlist z
  let A := (List.finRange b).erase i
  have e : A.length=b-1 := by
    unfold A
    rw [List.length_erase_of_mem ((ground b).all i),List.length_finRange]
  let rows := fun j : Fin b => L.map (fun W => mark W j)
  have c := NetRoute.flat (L:=A) (f:=rows) (b:=u)
    (fun _ _ => by unfold rows; rwa [List.length_map])
  rw [e] at c
  apply Nat.le_trans _ c
  apply BlockTools.bound a
  rintro Y ⟨T,j,q,v,rfl⟩
  exact List.mem_flatMap.mpr ⟨_,(List.mem_erase_of_ne v).mpr ((ground b).all j),
    List.mem_map.mpr ⟨_,t T q,rfl⟩⟩

/-- Only the b-1 unedited choices can support the old target. Each
    projects into the greatest row family of the external link. -/
theorem before (h : hereditary P) (l : limit D s P)
    (t : Thin D (active P D r s k) r k u X) (i : Fin b)
    (short : (b-1)*u < k) :
    ¬live (faces (old (join P b) (mark (nil V) i)) (domain D b) (r+1) (s+1)) k (bare X b) := by
  intro a
  apply Nat.not_le_of_gt short
  apply budget (i:=i) t.few
  apply BlockTools.mono _ (extensions a)
  rintro W ⟨v,y⟩
  obtain ⟨T,j,rfl,_,_⟩ := full l y.1.1 y.2.1
  exact ⟨T,j,⟨slice h (fun _ p _ => p.1) y,bareSub.mp v⟩,
    fun e => y.1.2 (through.mpr ⟨fun _ t => t.elim,e.symm⟩),rfl⟩

theorem initial (h : hereditary P) (l : limit D s P)
    (t : Thin D (active P D r s k) r k u X) (i : Fin b)
    (short : (b-1)*u < k) (enough : k ≤ b*u) :
    gain (join P b) (domain D b) (mark (nil V) i) (r+1) (s+1) k := by
  obtain ⟨W,w,j⟩ := t.used
  have a := promoteRows (rows P D r s k) t.pos enough t.min
  have z := greatestRows (FaceAdjoin.her h) a (mark W i) ⟨_,_,w,rfl⟩
  have e : num (domain D b) (bare X b)=r+1 := (blanks D X b).trans t.size
  exact ⟨bare X b,⟨⟨FaceAdjoin.her h _ (mark W i) (bareSub.mpr j) z.1,fun p => (through.mp p).2⟩,e⟩,
    z.2.2 _ e (bareSub.mpr j), before h l t i short⟩

/-- k additional choices per new position preserve both sides of
    the membership test at the distinguished copy of the old object. -/
theorem raise (h : hereditary P) (hk : 0 < k) (i : Fin k)
    (v : gain P D E r s k) :
    gain (join P k) (domain D k) (mark E i) (r+1) (s+1) k := by
  obtain ⟨X,⟨o,n⟩,y,no⟩ := v
  obtain ⟨F,w,_⟩ := extensions y
  obtain ⟨j,a⟩ := w ⟨0,hk⟩
  have l := promoteRows (rows P D r s k) (show 0 < 1 by decide)
    (by simp : k ≤ k*1) (fun _ _ ⟨W,u,t⟩ => ⟨fun _ => W,fun _ => ⟨u,t⟩,fun _ _ _ => by omega⟩)
  have z := greatestRows (FaceAdjoin.her h) l (mark (F ⟨0,hk⟩) i) ⟨_,_,a,rfl⟩
  have e : num (domain D k) (mark X i)=r+1 := by rw [marks,n]
  exact ⟨_,⟨⟨marked.mpr o.1,fun p => o.2 (through.mp p).1⟩,e⟩,
    z.2.2 _ e (through.mpr ⟨j,rfl⟩),fun t => no (back h hk t)⟩

theorem chooseSize (pos : 0 < u) (lt : u < k) :
    ∃ b, 2 ≤ b ∧ b ≤ k ∧ (b-1)*u < k ∧ k ≤ b*u := by
  obtain ⟨b,p,e⟩ := FaceCompress.minimum (fun j : Nat => j)
    (A:=fun j => k ≤ j*u) (x:=k) (Nat.le_mul_of_pos_right _ pos)
  have small := e k (Nat.le_mul_of_pos_right _ pos)
  change k ≤ b*u at p
  have h : 2 ≤ b := by
    by_cases t : b ≤ 1
    · have z := Nat.mul_le_mul_right u t
      rw [Nat.one_mul] at z; omega
    omega
  exact ⟨b,h,small,Nat.lt_of_not_ge fun a => by have := e (b-1) a; omega,p⟩
end FaceInsert
