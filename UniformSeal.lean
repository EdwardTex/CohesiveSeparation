import HyperTriangle
import GateFamily

/- Padding a hereditary family by private points. The old domain is D.
   New faces cannot leave D, and large old faces cannot be blocked. -/
namespace UniformSeal
open DeltaFamily
variable {V : Type} {D E S : SetOf V} {P Q : Family V}

structure Seal (P Q : Family V) (D E : SetOf V) : Prop where
  agree : ∀ A, sub A D → (P A ↔ Q A)
  small : ∀ A, P A → sub A D
  key : ∀ A, Q A → sub E A → sub A D

theorem births (h : Seal P Q D E) : birth Q E S ↔ birth P E S := by
  rw [birthIff,birthIff]
  constructor
  · rintro ⟨⟨p,m⟩,s⟩
    exact ⟨⟨(h.agree S (h.key S p s)).mpr p,fun T q =>
      m T ((h.agree T (h.small T q)).mp q)⟩,s⟩
  · rintro ⟨⟨p,m⟩,s⟩
    exact ⟨⟨(h.agree S (h.small S p)).mp p,fun T q a =>
      m T ((h.agree T (h.key T q (comp s a))).mpr q) a⟩,s⟩

theorem losses (h : Seal P Q D E) (a : hereditary P) (b : hereditary Q) :
    loss Q E S ↔ loss P E S ∧ ∀ A, old Q E A → sub S A → sub A D := by
  rw [lossIff b,lossIff a]
  constructor
  · rintro ⟨m,T,x,u,l,e⟩
    have source := (births h).mp u
    have subD : sub S D := by
      rw [e]
      exact fun _ v => h.small T source.1.1 _ v.1
    refine ⟨⟨⟨⟨(h.agree _ subD).mpr m.1.1,m.1.2⟩,?_⟩,T,x,source,l,e⟩,
      fun A q s => comp (m.2 _ q s) subD⟩
    exact fun A q => m.2 A ⟨(h.agree A (h.small _ q.1)).mp q.1,q.2⟩
  · rintro ⟨⟨m,T,x,u,l,e⟩,safe⟩
    refine ⟨⟨⟨(h.agree _ (h.small _ m.1.1)).mp m.1.1,m.1.2⟩,?_⟩,
      T,x,(births h).mpr u,l,e⟩
    exact fun A q s => m.2 A ⟨(h.agree _ (safe A q s)).mpr q.1,q.2⟩ s

theorem noLoss (h : Seal P Q D E) (a : hereditary P) (b : hereditary Q)
    (n : ∀ T, ¬loss P E T) : ¬loss Q E S :=
  fun t => n S ((losses h a b).mp t).1

open UniformChange Cone BlockTools
variable {H : Family V} {r : Nat}

def ground (H : Family V) (D : SetOf V) (r : Nat) : Family V :=
  fun A => sub A D ∧ clique r H A

theorem her (H : Family V) (r : Nat) : hereditary (clique r H) :=
  fun _ _ t m A a s => m A a (comp s t)

theorem groundHer (H : Family V) (D : SetOf V) (r : Nat) :
    hereditary (ground H D r) :=
  fun _ _ t m => ⟨comp t m.1,her H r _ _ t m.2⟩

structure Private (H : Family V) (r : Nat) (D E : SetOf V) : Prop where
  key : ∀ A, clique r H A → sub E A → sub A D
  small : ∀ A, clique r H A → ¬ sub A D → ¬ Many (r+1) (fun x => D x ∧ A x)

theorem embed (p : Private H r D E) : Seal (ground H D r) (clique r H) D E :=
  ⟨fun _ a => ⟨And.right,fun t => ⟨a,t⟩⟩,fun _ h => h.1,p.key⟩

theorem large (p : Private H r D E) (w : Many (r+1) S) :
    loss (clique r H) E S ↔ loss (ground H D r) E S := by
  rw [losses (embed p) (groundHer _ _ _) (her _ _)]
  exact ⟨And.left,fun a => ⟨a,fun A t s => Classical.byContradiction fun n =>
    p.small A t.1 n (mono (fun _ u => ⟨a.1.1.1.1 _ u,s _ u⟩) w)⟩⟩

/- A private booster arm meets an old edge iff the old edge contains
   the foot. Two arms on opposite feet meet only at the private tip.
   The old edge never contains that tip. -/
def arm (D A : SetOf V) (x : V) := A x ∧ ∀ z, D z → A z → z = x
variable {A B C : SetOf V} {x y z : V}

theorem booster (l : arm D A x) (m : arm D B y) (n : x ≠ y)
    (t : HyperTriangle.meet A B) (c : sub C D) :
    HyperTriangle.tri A B C ↔ C x ∧ C y := by
  constructor
  · rintro ⟨_,⟨u,a,b⟩,⟨v,p,q⟩,_⟩
    exact ⟨l.2 u (c _ b) a ▸ b,m.2 v (c _ q) p ▸ q⟩
  · rintro ⟨a,b⟩
    refine ⟨t,⟨_,l.1,a⟩,⟨_,m.1,b⟩,?_⟩
    rintro ⟨u,h,v,g⟩
    exact n ((l.2 u (c _ g) h).symm.trans (m.2 u (c _ g) v))

theorem oneFoot (l : arm D A x) (b : sub B D) (c : sub C D) :
    ¬HyperTriangle.tri A B C := by
  rintro ⟨⟨u,h,p⟩,⟨v,i,q⟩,_,no⟩
  exact no ⟨_,l.1,l.2 _ (b _ p) h ▸ p,l.2 _ (c _ q) i ▸ q⟩

variable {I : Type} {G : I → SetOf V} {P₀ : SetOf I} {K k : Nat}

theorem flat (rank : I → Nat) (lo : ∀ i, P₀ i → Many K (HyperTriangle.link G P₀ i))
    (hi : HyperTriangle.thin G (fun _ => False) rank (K+1)) (i : I) :
    HyperTriangle.level G P₀ k i ↔ P₀ i ∧ k ≤ K := by
  constructor
  · rintro ⟨U,m,g⟩
    refine ⟨g.1 _ m,Nat.le_of_not_gt (fun n => ?_)⟩
    have h : HyperTriangle.good G P₀ (K+1) U := ⟨g.1,fun j u => weaken n (g.2 _ u)⟩
    exact HyperTriangle.prune h hi i m
  · exact fun p => ⟨P₀,p.1,reflSub _,fun j a => weaken p.2 (lo j a)⟩
end UniformSeal
