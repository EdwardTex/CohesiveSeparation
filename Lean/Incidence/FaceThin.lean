import FaceCompress
import FaceWidthPort

namespace FaceThin
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBarrier Incidence Cone
open FaceBlocks (nil)
open FaceMass (many)
open FaceAnchor (cut)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {P C : Family V}
  {X : SetOf V} {d m k u w : Nat}

def above (C : Family V) (X : SetOf V) := fun W => C W ∧ sub X W

/-- A stable row family. It may omit some full faces of the host. -/
structure Rows (D : List V) (P C : Family V) (d m k : Nat) : Prop where
  top : ∀ W, C W → P W ∧ num D W=m
  pay : ∀ X, num D X=d → occurs C X → Many k (above C X)

theorem greatestRows (h : hereditary P) (r : Rows D P C d m k) :
    sub C (active P D d m k) := by
  let S := fun X => num D X=d ∧ occurs C X
  have g : good (faces P D d m) k S := by
    rintro X ⟨n,o⟩
    obtain ⟨W,t,i⟩ := o
    refine ⟨⟨h _ _ i (r.top _ t).1,n⟩,BlockTools.mono ?_ (r.pay X n ⟨_,t,i⟩)⟩
    rintro T ⟨a,j⟩
    exact ⟨r.top _ a,⟨n,j⟩,fun _ p => ⟨p.1,_,a,p.2⟩⟩
  intro W t
  exact ⟨(r.top _ t).1,(r.top _ t).2,fun _ n j => ⟨S,g,n,_,t,j⟩⟩

theorem rows (P : Family V) (D : List V) (d m k : Nat) :
    Rows D P (active P D d m k) d m k := by
  refine ⟨fun _ a => ⟨a.1,a.2.1⟩,?_⟩
  rintro X n ⟨W,a,i⟩
  exact BlockTools.mono (fun _ j => ⟨j.2,j.1⟩) (extensions (a.2.2 X n i))

theorem nonempty (h : hereditary P) (t : cert D d m k P) :
    ∃ W, active P D d m k W := by
  obtain ⟨R,⟨W,a⟩,l,r⟩ := t
  exact ⟨W,greatestRows h (C:=R) ⟨l,fun X i ⟨_,b,j⟩ => r _ b _ j i⟩ W a⟩

/-- The (d+1)-sets used by the greatest surviving family have a
    positive minimum multiplicity strictly below k. -/
structure Thin (D : List V) (C : Family V) (d k u : Nat) (X : SetOf V) : Prop where
  size : num D X=d+1
  used : occurs C X
  pos : 0 < u
  lt : u < k
  min : ∀ Y, num D Y=d+1 → occurs C Y → Many u (above C Y)
  few : ¬Many (u+1) (above C X)

theorem least (o : Ground Ω) (t : num D X=d+1) (i : occurs C X)
    (l : ¬Many k (above C X)) : ∃ u Y, Thin D C d k u Y := by
  obtain ⟨Y,⟨n,j⟩,z⟩ := FaceCompress.minimum (fun A => num Ω (above C A))
    (A:=fun A => num D A=d+1 ∧ occurs C A) ⟨t,i⟩
  obtain ⟨W,a⟩ := j
  have e := Mass.one (o.all W) (show above C Y W from a)
  refine ⟨_,Y,n,⟨W,a⟩,e,?_,fun T v b => (many o).mpr (z T ⟨v,b⟩),?_⟩
  · exact Nat.lt_of_not_ge fun r => l ((many o).mpr (Nat.le_trans r (z _ ⟨t,i⟩)))
  exact fun r => Nat.not_succ_le_self _ ((many o).mp r)

theorem weak (g : Ground D) (o : Ground Ω) (h : hereditary P)
    (l : limit D m P) (p : 2 ≤ k) (dm : d < m) (t : cert D d m k P)
    (minimal : ∀ A, cert D d m k (cut P A) → num Ω (maximal P) ≤ num Ω (maximal (cut P A))) :
    ∃ u X, Thin D (active P D d m k) d k u X := by
  let R := active P D d m k
  obtain ⟨W,w⟩ := nonempty h t
  obtain ⟨Y,_,j,n⟩ := fill g (A:=nil V) (B:=W) (r:=d)
    (fun _ i => i.elim) (by rw [FaceBlocks.zero]; omega) (by rw [w.2.1]; omega)
  obtain ⟨A,B,a,b,ne⟩ := HubTruss.pair (BlockTools.weaken p ((rows P D d m k).pay Y n ⟨W,w,j⟩))
  obtain ⟨x,v,u⟩ : ∃ x, A x ∧ ¬B x := by
    apply Classical.byContradiction; intro bad
    exact ne (same g (fun z i => Classical.byContradiction fun r => bad ⟨z,i,r⟩)
      (a.1.2.1.trans b.1.2.1.symm))
  let S := put (nil V) x
  apply Classical.byContradiction
  intro no
  have y : cert D d m k (cut P S) := by
    refine ⟨FaceMass.pin R x,⟨A,a.1,v⟩,?_,?_⟩
    · rintro T ⟨f,i⟩
      exact ⟨(FaceAnchor.reduce h (fun _ t => t.elim False.elim (fun e => e.symm ▸ i))).mpr f.1,f.2.1⟩
    rintro T ⟨f,i⟩ U z m'
    by_cases r : U x
    · exact BlockTools.mono (fun _ e => ⟨⟨e.1,e.2 _ r⟩,e.2⟩)
        ((rows P D d m k).pay U m' ⟨_,f,z⟩)
    have b : Many k (above R (put U x)) := Classical.byContradiction fun fail =>
      no (least o (by rw [plus g _ r,m']) ⟨T,f,fun _ e => e.elim (z _) (fun e => e.symm ▸ i)⟩ fail)
    exact BlockTools.mono (fun _ e => ⟨⟨e.1,e.2 _ (.inr rfl)⟩,fun _ t => e.2 _ (.inl t)⟩) b
  have z := Mass.strict (o.all B) (cap g l B b.1.1 b.1.2.1)
    (show ¬maximal (cut P S) B from fun f => u (((FaceAnchor.maximalIff h).mp f).2 _ (.inr rfl)))
    (fun _ _ f => ((FaceAnchor.maximalIff h).mp f).1)
  exact Nat.not_lt_of_ge (minimal S y) z

/-- Choose one star. Even short maximal faces of this star are original facets. -/
theorem chooseStar (g : Ground D) (h : hereditary P) (l : limit D m P)
    (p : 2 ≤ k) (dm : d < m) (t : cert D d m k P) :
    ∃ A u X, P A ∧ Thin D (active (cut P A) D d m k) d k u X := by
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  have base : cut P (nil V)=P := by
    funext Y; exact propext (FaceAnchor.reduce h (fun _ t => t.elim))
  obtain ⟨A,i,e⟩ := FaceCompress.minimum (A:=fun A => cert D d m k (cut P A))
    (fun A => num Ω (maximal (cut P A))) (x:=nil V) (show cert D d m k (cut P (nil V)) by rwa [base])
  have z (B) (f : cert D d m k (cut (cut P A) B)) :
      num Ω (maximal (cut P A)) ≤ num Ω (maximal (cut (cut P A) B)) := by
    have j : cut (cut P A) B=cut P (union A B) := by
      funext Y
      have u : union A (union B Y) = union (union A B) Y := by
        funext x; exact propext or_assoc.symm
      unfold cut; rw [u]
    rw [j] at f ⊢
    exact e _ f
  have capA : limit D m (cut P A) := fun W v => l _ (h _ _ (fun _ m => .inr m) v)
  obtain ⟨u,X,y⟩ := weak g o (FaceAnchor.restrict h) capA p dm i z
  obtain ⟨_,⟨W,a⟩,r,_⟩ := i
  exact ⟨A,u,X,h _ _ (fun _ t => .inl t) (r _ a).1,y⟩
end FaceThin
