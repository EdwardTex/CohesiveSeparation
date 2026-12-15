import KeyedPort
import PartFaces

namespace PartLink
open FaceCount PartFaces DeltaFamily Keyed KeyedPort Mass
variable {V I : Type} {D : List V} {P : Family V} {r : Nat} {c : V → I}
  {t : I → Nat} {E X : SetOf V}

def keep (E : SetOf V) (X : SetOf V) := ¬sub E X

theorem edit : Edit (model P D r c t) (keep E) (sub E) where
  closed := fun _ _ _ _ _ _ f _ h a => f (comp a h.2)
  fresh := by
    rintro a i k w u ⟨_,_,rfl⟩
    exact comp (Classical.byContradiction u) (fun _ h => .inl h)

theorem previous :
    live (before (model P D r c t) (keep E) (sub E)) = atRank (old P E) D r c t := by
  apply antisym
  · rintro x ⟨S,h,m⟩
    refine ⟨S,fun a u => ⟨⟨⟨(h a u).1.1.1,(h a u).1.2⟩,(h a u).1.1.2⟩,
      fun i j => BlockTools.mono ?_ ((h a u).2 i j)⟩,m⟩
    rintro k ⟨w,⟨⟨g,p,l⟩,n⟩,d⟩
    exact ⟨w,⟨g,⟨p,n⟩,l⟩,d⟩
  rintro x ⟨S,h,m⟩
  refine ⟨S,fun a u => ⟨⟨⟨(h a u).1.1.1,(h a u).1.2⟩,(h a u).1.1.2⟩,
    fun i j => BlockTools.mono ?_ ((h a u).2 i j)⟩,m⟩
  rintro k ⟨w,⟨g,⟨p,n⟩,l⟩,d⟩
  exact ⟨w,⟨⟨g,p,l⟩,n⟩,d⟩

abbrev possible (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat)
    (E : SetOf V) := free (model P D r c t) (keep E)

/-- Only old rank-r subfaces of new witnesses whose new subfaces
    pass the first peel need to be checked. -/
def arm (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat)
    (E X : SetOf V) :=
  ¬sub E X ∧ num D X = r ∧ ∃ W, P W ∧ sub E W ∧ num D W = r+1 ∧ sub X W ∧
    ∀ Y, num D Y = r → sub Y W → sub E Y → possible P D r c t E Y

theorem localize (d : Ground D) :
    sub (port (model P D r c t) (keep E) (sub E)) (arm P D r c t E) := by
  rintro x ⟨b,a,i,k,w,⟨_,u⟩,m,⟨e,p,rfl⟩,n,h,g⟩
  have size : num D a = r := u
  have q : num D (put a k) = r+1 := by
    rw [plus d a (fun v => m k v e),size]
  have y : num D x = r ∧ sub x (put a k) := by
    rcases g with rfl|z
    · exact ⟨size,fun _ v => .inl v⟩
    exact z
  exact ⟨b,y.1,_,p,n,q,y.2,fun Y l s _ => h Y ⟨l,s⟩⟩

theorem test (d : Ground D) (cert : sub (arm P D r c t E) (atRank P D r c t)) :
    (changed P D r c t E ↔ ∃ X, arm P D r c t E X ∧ ¬atRank (old P E) D r c t X) ∧
    ∀ X, sub E X → (atRank P D r c t X ↔ possible P D r c t E X) := by
  have u := automatic edit (comp (localize d) cert)
  constructor
  · constructor
    · intro g
      have z : gain (model P D r c t) (keep E) (sub E) := by
        unfold gain
        rw [previous]
        exact g
      obtain ⟨x,h,m⟩ := u.1.mp z
      rw [previous] at m
      exact ⟨x,localize d _ h,m⟩
    rintro ⟨x,h,m⟩
    exact ⟨x,h.1,cert _ h,m⟩
  exact fun x h => u.2 x (fun v => v h)

end PartLink
