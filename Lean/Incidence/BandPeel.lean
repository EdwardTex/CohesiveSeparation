import Keyed

/- A segment relates two overlapping boundary assignments to the bits
   reported by its checks. Only feasible traces are combined. -/
namespace BandPeel
open DeltaFamily Keyed
variable {X I J K A D U W : Type}

abbrev Block (X I : Type) := SetOf X → SetOf X → SetOf I → Prop
def anyBit (a : K → SetOf X) : SetOf X := fun x => ∃ i, a i x

def Closed (F : Block X I) :=
  ∀ {K : Type}, Nonempty K → ∀ l r v, (∀ i : K, F (l i) (r i) (v i)) →
    F (anyBit l) (anyBit r) (anyBit v)

def rel (F : Block X I) (a b : SetOf X) := ∃ v, F a b v
def out (F : Block X I) (a b : SetOf X) : SetOf I :=
  fun i => ∃ v, F a b v ∧ v i
def chain (F : Block X I) (G : Block X J) : Block X (Sum I J) :=
  fun a b v => ∃ m, F a m (fun i => v (.inl i)) ∧ G m b (fun i => v (.inr i))
def mid (F : Block X I) (G : Block X J) (a b : SetOf X) : SetOf X :=
  fun x => ∃ m, rel F a m ∧ rel G m b ∧ m x

variable {F : Block X I} {G : Block X J} {a b : SetOf X}

theorem combine : rel (chain F G) a b ↔ ∃ m, rel F a m ∧ rel G m b := by
  constructor
  · rintro ⟨v,m,p,q⟩
    exact ⟨m,⟨_,p⟩,⟨_,q⟩⟩
  rintro ⟨m,⟨v,p⟩,⟨w,q⟩⟩
  exact ⟨Sum.elim v w,m,p,q⟩

theorem concat (u : Closed F) (v : Closed G) : Closed (chain F G) := by
  intro K h l r w p
  let m i := Classical.choose (p i)
  exact ⟨anyBit m,u h l m _ (fun i => (Classical.choose_spec (p i)).1),
    v h m r _ (fun i => (Classical.choose_spec (p i)).2)⟩

theorem constant (h : Nonempty K) (v : SetOf X) : anyBit (fun _ : K => v) = v :=
  funext fun _ => propext ⟨fun p => p.elim fun _ q => q,fun q => ⟨Classical.choice h,q⟩⟩

theorem greatestOut (u : Closed F) (p : rel F a b) : F a b (out F a b) := by
  let T := {v // F a b v}
  have h : Nonempty T := p.elim fun v r => ⟨⟨v,r⟩⟩
  have q := u h (fun _ => a) (fun _ => b) (fun t => t.val) (fun t => t.property)
  rw [constant h,constant h] at q
  have e : anyBit (fun t : T => t.val) = out F a b :=
    funext fun _ => propext ⟨fun ⟨t,z⟩ => ⟨_,t.property,z⟩,fun ⟨v,s,z⟩ => ⟨⟨v,s⟩,z⟩⟩
  rwa [← e]

theorem split (u : Closed F) (v : Closed G) (p : rel (chain F G) a b) :
    F a (mid F G a b) (fun i => out (chain F G) a b (.inl i)) ∧
    G (mid F G a b) b (fun i => out (chain F G) a b (.inr i)) := by
  let T := {t : SetOf X × SetOf (Sum I J) //
    F a t.1 (fun i => t.2 (.inl i)) ∧ G t.1 b (fun i => t.2 (.inr i))}
  obtain ⟨w,m,c,d⟩ := p
  have h : Nonempty T := ⟨⟨(m,w),c,d⟩⟩
  have center : anyBit (fun t : T => t.val.1) = mid F G a b := by
    apply funext; intro x; apply propext
    constructor
    · rintro ⟨t,y⟩
      exact ⟨_,⟨_,t.property.1⟩,⟨_,t.property.2⟩,y⟩
    rintro ⟨j,⟨l,s⟩,⟨r,t⟩,y⟩
    exact ⟨⟨(j,Sum.elim l r),s,t⟩,y⟩
  have bits : anyBit (fun t : T => t.val.2) = out (chain F G) a b := by
    apply funext; intro i; apply propext
    constructor
    · rintro ⟨t,z⟩
      exact ⟨_,⟨_,t.property⟩,z⟩
    rintro ⟨l,⟨j,s⟩,z⟩
    exact ⟨⟨(j,l),s⟩,z⟩
  rw [← center,← bits]
  have left := u h (fun _ => a) (fun t => t.val.1)
    (fun t i => t.val.2 (.inl i)) (fun t => t.property.1)
  have right := v h (fun t => t.val.1) (fun _ => b)
    (fun t i => t.val.2 (.inr i)) (fun t => t.property.2)
  rw [constant h] at left right
  exact ⟨left,right⟩

theorem decode (u : Closed F) (v : Closed G) (p : rel (chain F G) a b) :
    out (chain F G) a b = Sum.elim (out F a (mid F G a b)) (out G (mid F G a b) b) := by
  obtain ⟨s,t⟩ := split u v p
  apply funext
  rintro (i|i) <;> apply propext
  · refine ⟨fun h => ⟨_,s,h⟩,?_⟩
    rintro ⟨w,q,h⟩
    exact ⟨Sum.elim w (fun j => out (chain F G) a b (.inr j)),⟨_,q,t⟩,h⟩
  refine ⟨fun h => ⟨_,t,h⟩,?_⟩
  rintro ⟨w,q,h⟩
  exact ⟨Sum.elim (fun j => out (chain F G) a b (.inl j)) w,⟨_,s,q⟩,h⟩

theorem same {x y : SetOf I} {s t : SetOf J} :
    Sum.elim x s = Sum.elim y t ↔ x = y ∧ s = t := by
  refine ⟨fun h => ⟨funext fun i => congrFun h (.inl i),
    funext fun j => congrFun h (.inr j)⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

/-- Local keyed tests on a sliding band, including duplicate proofs. -/
theorem unionTest (g : Graph A D U W) {i : A} {L : K → SetOf A}
    (t : ∀ j, L j i → step g (L j) i) :
    anyBit L i → step g (anyBit L) i := by
  rintro ⟨j,p⟩
  exact mono g (fun _ h => ⟨j,h⟩) i (t j p)
end BandPeel
