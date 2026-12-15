import QuotaTransfer
import GapQuota

/- The cone of the edit is exactly the part forced by the new facets.
   Compute the potential ports there and test them a second time. -/
namespace QuotaCone
open DeltaFamily FaceCount Mass PartFaces GapQuota Keyed KeyedPort KeyedDeficit
variable {V I : Type} {P : Family V} {D : List V} {r s : Nat} {c : V → I}
  {E X : SetOf V} {asks : SetOf V → SetOf I → Prop} {t : SetOf I → Nat}

def cone (P : Family V) (E X : SetOf V) := P (union X E)
def stays (E X : SetOf V) := ¬sub E X

local notation "G" => quota P D r s c asks t
local notation "C" => quota (cone P E) D r s c asks t
local notation "B" => stays E
local notation "N" => sub E

theorem edit : Edit G B N where
  closed := fun _ _ _ _ _ _ f _ a b => f (comp b a.2)
  fresh := fun _ _ _ _ u w => comp (Classical.byContradiction u) w.1

theorem onCone (her : hereditary P) {Z} (e : sub E Z) : cone P E Z ↔ P Z :=
  ⟨her _ _ (fun _ h => .inl h),her _ _ (fun _ h => h.elim id (e _))⟩

theorem upperExact (her : hereditary P) : free G B = free C B := by
  have both (S : Family V) (Y) (u : ¬stays E Y) :
      step G S Y ↔ step C S Y := by
    have e : sub E Y := Classical.byContradiction u
    constructor
    · rintro ⟨⟨p,n⟩,f⟩
      refine ⟨⟨(onCone her e).mpr p,n⟩,fun j a => BlockTools.mono ?_ (f j a)⟩
      rintro k ⟨w,⟨z,b,g⟩,d⟩
      exact ⟨w,⟨z,(onCone her (comp e z)).mpr b,g⟩,d⟩
    · rintro ⟨⟨p,n⟩,f⟩
      refine ⟨⟨(onCone her e).mp p,n⟩,fun j a => BlockTools.mono ?_ (f j a)⟩
      rintro k ⟨w,⟨z,b,g⟩,d⟩
      exact ⟨w,⟨z,(onCone her (comp e z)).mp b,g⟩,d⟩
  exact antisym (cap fun y m n => (both _ _ n).mp ((respond _ _ _ y m).2 n))
    (cap fun y m n => (both _ _ n).mpr ((respond _ _ _ y m).2 n))

theorem ports (her : hereditary P) : port G B N = port C B N := by
  apply antisym
  · rintro x ⟨b,y,j,k,w,⟨_,n⟩,a,⟨i,p,h⟩,e,d,l⟩
    have q := (onCone her e).mpr p
    have py : cone P E y := her _ _ (fun _ u => u.elim (i _) (e _)) p
    change sub _ (free G B) at d
    rw [upperExact (E:=E) her] at d
    exact ⟨b,y,j,k,w,⟨py,n⟩,a,⟨i,q,h⟩,e,d,l⟩
  · rintro x ⟨b,y,j,k,w,⟨_,n⟩,a,⟨i,p,h⟩,e,d,l⟩
    have q := (onCone her e).mp p
    change sub _ (free C B) at d
    rw [←upperExact her] at d
    exact ⟨b,y,j,k,w,⟨her _ _ i q,n⟩,a,⟨i,q,h⟩,e,d,l⟩

theorem lift (her : hereditary P) : sub (live C) (live G) := by
  have drop : sub (cone P E) P := fun _ u => her _ _ (fun _ v => .inl v) u
  rintro x ⟨S,f,m⟩
  refine ⟨S,fun y h => ⟨⟨drop _ (f y h).1.1,(f y h).1.2⟩,
    fun j a => BlockTools.mono ?_ ((f y h).2 j a)⟩,m⟩
  rintro k ⟨w,⟨i,p,g⟩,d⟩
  exact ⟨w,⟨i,drop _ p,g⟩,d⟩

theorem object (her : hereditary P) : sub (port C B N) (C).obj := by
  rintro x ⟨_,y,_,_,w,o,_,q,e,_,u⟩
  rcases u with k|⟨n,i⟩
  · exact k ▸ o
  exact ⟨her _ _ (fun _ l => l.elim (i _) (e _)) ((onCone her e).mp q.2.1),n⟩

theorem lookup (her : hereditary P)
    (ok : ∀ y j, ¬deficit C (port C B N) y j) :
    (gain G B N ↔ ∃ x, port C B N x ∧ ¬live (before G B N) x) ∧
      ∀ x, ¬B x → (live G x ↔ free C B x) := by
  have p : sub (port G B N) (live G) := by
    rw [ports her]
    exact comp ((test (object her)).mpr ok) (lift her)
  have u := automatic edit p
  rw [ports her,upperExact her] at u
  exact u

/-- The new trigger and the failing request need not be different. -/
theorem trigger
    (complete : ∀ w, cone P E w → num D w = s → ∀ y, num D y = r → sub y w →
      ∃ j, asks y j ∧ covers c w j)
    {i} (bad : deficit C (port C B N) X i) :
    ∃ j w, asks X j ∧ sub E w ∧ raw (cone P E) D s c X j w ∧
      ∀ y, num D y = r → sub y w → free C (port C B N) y := by
  have recip (z i k w) (g : (C).rule z i k w) (_ : sub E w) (y : (C).dep w X) :
      ∃ j k, (C).asks X j ∧ (C).rule X j k w := by
    obtain ⟨j,a,h⟩ := complete w g.2.1 g.2.2.1 X y.1 y.2
    exact ⟨j,w,a,y.2,g.2.1,g.2.2.1,rfl,h⟩
  obtain ⟨j,k,w,a,g,n,u⟩ := useful edit bad.1 recip
  exact ⟨j,w,a,n,⟨g.1,g.2.1,g.2.2.1,g.2.2.2.2⟩,fun y b h => u y ⟨b,h⟩⟩

end QuotaCone
