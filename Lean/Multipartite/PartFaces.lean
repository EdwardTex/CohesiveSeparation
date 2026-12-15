import Keyed
import FaceCount
import PartProfile

namespace PartFaces
open DeltaFamily FaceCount Mass Cone
variable {V I : Type} {D : List V} {P : Family V} {r : Nat} {c : V → I}
  {t : I → Nat} {E X F K : SetOf V}

def missing (c : V → I) (X : SetOf V) (i : I) := ∀ v, X v → c v ≠ i
def rainbow (c : V → I) (F : SetOf V) := ∀ x y, F x → F y → c x = c y → x = y
def full (c : V → I) (F : SetOf V) := ∀ i, ∃ v, F v ∧ c v = i

def model (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat) :
    Keyed.Graph (SetOf V) I V (SetOf V) :=
  ⟨fun X => P X ∧ num D X = r,missing c,fun _ => t,
   fun X i z W => c z = i ∧ P W ∧ W = put X z,
   fun W Y => num D Y = r ∧ sub Y W⟩

abbrev atRank (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat) :=
  Keyed.live (model P D r c t)

theorem supports (l : atRank P D r c t X) {i : I} (m : missing c X i) :
    Many (t i) (fun z => c z = i ∧ P (put X z) ∧
      ∀ Y, num D Y = r → sub Y (put X z) → atRank P D r c t Y) := by
  apply BlockTools.mono _ ((Keyed.greatest X l).2 i m)
  rintro z ⟨W,⟨e,p,w⟩,all⟩
  subst W
  exact ⟨e,p,fun Y n u => all Y ⟨n,u⟩⟩

theorem lift (h : sub P Q) : sub (atRank P D r c t) (atRank Q D r c t) := by
  rintro X ⟨S,g,u⟩
  refine ⟨S,fun Y m => ⟨⟨h _ (g Y m).1.1,(g Y m).1.2⟩,fun i b =>
    BlockTools.mono ?_ ((g Y m).2 i b)⟩,u⟩
  rintro z ⟨W,⟨e,p,w⟩,all⟩
  exact ⟨W,⟨e,h _ p,w⟩,all⟩

def changed (P : Family V) (D : List V) (r : Nat) (c : V → I)
    (t : I → Nat) (E : SetOf V) :=
  ∃ X, ¬sub E X ∧ atRank P D r c t X ∧ ¬atRank (old P E) D r c t X

def single (P : Family V) (E F : SetOf V) := ∀ W, P W → sub E W → sub W F

theorem cover (d : Ground D) (h : hereditary P) (u : ∀ W, birth P E W → W = F) :
    single P E F := by
  intro W p e
  obtain ⟨m,i⟩ := NetDelta.complete h d.all p
  exact u _ (birthIff.mpr ⟨m,comp e i⟩) ▸ i

/-- Some promoted old object lies in the unique birth. A rank-r
    subface of the same witness contains the entire edit. -/
theorem cause (d : Ground D) (b : single P E F) (n : num D E ≤ r)
    (h : changed P D r c t E) :
    (∃ X, sub X F ∧ ¬sub E X ∧ atRank P D r c t X ∧ ¬atRank (old P E) D r c t X) ∧
    ∃ Y, sub E Y ∧ atRank P D r c t Y := by
  let L := atRank P D r c t
  let O := atRank (old P E) D r c t
  have w : ∃ X W, ¬sub E X ∧ L X ∧ ¬O X ∧ sub X W ∧ P W ∧ sub E W ∧
      ∀ Y, num D Y = r → sub Y W → L Y := by
    apply Classical.byContradiction
    intro no
    obtain ⟨X,e,l,a⟩ := h
    let S := fun Y => ¬sub E Y ∧ L Y
    apply a
    refine ⟨S,?_,e,l⟩
    rintro Y ⟨f,q⟩
    have m := Keyed.greatest Y q
    refine ⟨⟨⟨m.1.1,f⟩,m.1.2⟩,?_⟩
    intro i j
    by_cases o : O Y
    · have s : sub O S := fun Z p => ⟨(Keyed.greatest Z p).1.1.2,lift (fun _ z => z.1) Z p⟩
      exact (Keyed.mono _ s Y (Keyed.greatest Y o)).2 i j
    apply BlockTools.mono _ (supports q j)
    rintro z ⟨k,p,v⟩
    have y : sub Y (put Y z) := fun _ u => .inl u
    have a' : ¬sub E (put Y z) := fun u => no ⟨Y,_,f,q,o,y,p,u,v⟩
    exact ⟨_,⟨k,⟨p,a'⟩,rfl⟩,fun Z u => ⟨fun g => a' (comp g u.2),v _ u.1 u.2⟩⟩
  obtain ⟨X,W,e,l,o,x,p,a,v⟩ := w
  have le : r ≤ num D W := (Keyed.greatest X l).1.2 ▸
    (Mass.mono D (fun _ _ => x _) : num D X ≤ num D W)
  obtain ⟨Y,i,j,k⟩ := fill d a n le
  exact ⟨⟨X,comp x (b W p a),e,l,o⟩,Y,i,v _ k j⟩

theorem uniqueKey (b : single P E F) (u : rainbow c F) (e : sub E X)
    (l : atRank P D r c t X) {i : I} (m : missing c X i) (pos : Part.Positive t) :
    t i ≤ 1 ∧ ∃ z, F z ∧ c z = i ∧
      ∀ Y, num D Y = r → sub Y (put X z) → atRank P D r c t Y := by
  have a := supports l m
  have inside : ∀ z, P (put X z) → F z :=
    fun _ p => b _ p (fun _ q => .inl (e _ q)) _ (.inr rfl)
  obtain ⟨z,k,p,v⟩ := Part.get (pos i) a
  exact ⟨BlockTools.single z a (fun y q => u y z (inside y q.2.1) (inside z p)
    (q.1.trans k.symm)),z,inside z p,k,v⟩

theorem necessary (d : Ground D) (b : single P E F) (u : rainbow c F)
    (e : sub E X) (l : atRank P D r c t X) (pos : Part.Positive t)
    (spare : ∀ Y, num D Y = r → ∃ i, missing c Y i) :
    full c F ∧ ∀ i, missing c E i → t i ≤ 1 := by
  have m := (Keyed.greatest X l).1
  have x := b X m.1 e
  have split (i : I) : missing c X i ∨ ∃ v, X v ∧ c v = i := by
    by_cases j : ∃ v, X v ∧ c v = i
    · exact .inr j
    exact .inl (fun v p q => j ⟨v,p,q⟩)
  constructor
  · intro i
    rcases split i with a|⟨v,p,q⟩
    · obtain ⟨z,f,k,_⟩ := (uniqueKey b u e l a pos).2
      exact ⟨z,f,k⟩
    exact ⟨v,x _ p,q⟩
  intro i j
  rcases split i with a|⟨v,p,q⟩
  · exact (uniqueKey b u e l a pos).1
  obtain ⟨s,a⟩ := spare X m.2
  obtain ⟨z,_,k,vv⟩ := (uniqueKey b u e l a pos).2
  have nz : ¬X z := fun t => a z t k
  have nv : z ≠ v := fun eq => nz (eq.symm ▸ p)
  let Y := drop (put X z) v
  have y : num D Y = r := by
    have eq : num D Y + 1 = num D (put X z) :=
      FrozenBound.minus d.nd _ _ (d.all v) (.inl p)
    rw [plus d X nz,show num D X = r from m.2] at eq
    omega
  have ey : sub E Y := fun w g => ⟨.inl (e w g),fun eq => j v (eq ▸ g) q⟩
  apply (uniqueKey b u ey (vv Y y (fun _ g => g.1)) _ pos (i:=i)).1
  rintro w ⟨h,n⟩ eq
  rcases h with h|rfl
  · exact n (u _ _ (x _ h) (x _ p) (eq.trans q.symm))
  exact a v p (q.trans (eq.symm.trans k))

theorem product (block : ∀ Y, sub Y K → rainbow c Y → P Y)
    (cap : ∀ i, Many (t i) (fun z => K z ∧ c z = i))
    (x : sub X K) (n : num D X = r) (a : rainbow c X) : atRank P D r c t X := by
  refine ⟨fun Y => sub Y K ∧ num D Y = r ∧ rainbow c Y,?_,x,n,a⟩
  rintro Y ⟨j,m,b⟩
  refine ⟨⟨block _ j b,m⟩,?_⟩
  intro i s
  apply BlockTools.mono _ (cap i)
  rintro z ⟨p,k⟩
  have v : sub (put Y z) K := fun _ g => g.elim (j _) (fun e => e.symm ▸ p)
  have h : rainbow c (put Y z) := by
    rintro w y (f|rfl) (g|rfl) e
    · exact b _ _ f g e
    · exact (s w f (e.trans k)).elim
    · exact (s y g (e.symm.trans k)).elim
    · rfl
  exact ⟨_,⟨k,block _ v h,rfl⟩,fun _ q => ⟨comp q.2 v,q.1,
    fun _ _ f g => h _ _ (q.2 _ f) (q.2 _ g)⟩⟩

theorem backup (h : hereditary P) (proper : ∀ S, P S → rainbow c S)
    (b : birth P E F) (f : full c F) (lossless : ∀ U, ¬loss P E U)
    {a : V} (m : E a) :
    ∃ z, z ≠ a ∧ c z = c a ∧ old P E (put (drop F a) z) := by
  have q : old P E (drop F a) :=
    ⟨h _ _ (fun _ p => p.1) b.1.1, fun e => (e a m).2 rfl⟩
  have ext : ∃ U, old P E U ∧ sub (drop F a) U ∧ ¬sub U (drop F a) := by
    apply Classical.byContradiction
    intro no
    exact lossless _ ((lossIff h).mpr ⟨⟨q,fun U p i => Classical.byContradiction
      fun j => no ⟨U,p,i,j⟩⟩,F,a,b,m,rfl⟩)
  obtain ⟨U,p,i,j⟩ := ext
  obtain ⟨z,u,n⟩ : ∃ z, U z ∧ ¬drop F a z := Classical.byContradiction fun no =>
    j (fun z v => Classical.byContradiction fun w => no ⟨z,v,w⟩)
  have nz : z ≠ a := by
    intro e
    apply p.2
    intro w v
    by_cases eq : w = a
    · exact (e.trans eq.symm) ▸ u
    exact i w ⟨(birthIff.mp b).2 w v,eq⟩
  obtain ⟨y,g,k⟩ := f (c z)
  have eq : y = a := Classical.byContradiction fun ne =>
    n ⟨(proper U p.1 y z (i y ⟨g,ne⟩) u k) ▸ g,nz⟩
  have subU : sub (put (drop F a) z) U := fun _ r => r.elim (i _) (fun e => e.symm ▸ u)
  exact ⟨z,nz,k.symm.trans (congrArg c eq),h _ _ subU p.1,fun g => p.2 (comp g subU)⟩

theorem unitFrozen (d : Ground D) (h : hereditary P) (proper : ∀ S, P S → rainbow c S)
    (b : birth P E F) (one : single P E F) (lossless : ∀ U, ¬loss P E U)
    (n : num D E ≤ r) (spare : ∀ Y, num D Y = r → ∃ i, missing c Y i) :
    ¬changed P D r c (fun _ => 1) E := by
  intro flag
  obtain ⟨⟨X,x,e,l,no⟩,Y,j,k⟩ := cause d one n flag
  have f := (necessary d one (proper _ b.1.1) j k (fun _ => Nat.zero_lt_succ _) spare).1
  obtain ⟨a,m,v⟩ : ∃ a, E a ∧ ¬X a := Classical.byContradiction fun g =>
    e (fun a y => Classical.byContradiction fun u => g ⟨a,y,u⟩)
  obtain ⟨z,_,q,p⟩ := backup h proper b f lossless m
  apply no
  refine product (K:=put (drop F a) z)
    (fun _ w _ => ⟨h _ _ w p.1,fun y => p.2 (comp y w)⟩) ?_
    (fun _ y => .inl ⟨x _ y,fun g => v (g ▸ y)⟩)
    (Keyed.greatest X l).1.2 (proper X (Keyed.greatest X l).1.1)
  intro i
  obtain ⟨w,g,u⟩ := f i
  by_cases t : w = a
  · subst w
    exact Part.one (v:=z) ⟨.inr rfl,q.trans u⟩
  exact Part.one (v:=w) ⟨.inl ⟨g,t⟩,u⟩

theorem lowFlag (d : Ground D) (h : hereditary P) (proper : ∀ S, P S → rainbow c S)
    (b : birth P E F) (one : single P E F) (lossless : ∀ U, ¬loss P E U)
    (n : num D E ≤ r) (spare : ∀ Y, num D Y = r → ∃ i, missing c Y i)
    {a : V} (m : E a) (two : t (c a) = 2) (other : ∀ i, i ≠ c a → t i = 1) :
    changed P D r c t E ↔ full c F ∧
      ∃ X, sub X F ∧ num D X = r ∧ ¬sub E X ∧ ¬atRank (old P E) D r c t X := by
  constructor
  · intro flag
    obtain ⟨⟨X,x,e,l,no⟩,Y,j,k⟩ := cause d one n flag
    have pos : Part.Positive t := by
      intro i
      by_cases g : i = c a
      · rw [g,two]; decide
      rw [other i g]; decide
    exact ⟨(necessary d one (proper _ b.1.1) j k pos spare).1,
      X,x,(Keyed.greatest X l).1.2,e,no⟩
  rintro ⟨f,X,x,rk,e,no⟩
  obtain ⟨z,nz,q,p⟩ := backup h proper b f lossless m
  have j : sub X (put F z) := fun _ y => .inl (x _ y)
  refine ⟨X,e,product ?_ ?_ j rk (fun _ _ v w => proper F b.1.1 _ _ (x _ v) (x _ w)),no⟩
  · intro Y y u
    by_cases v : Y z
    · apply h _ _ _ p.1
      intro w g
      rcases y w g with s|s
      · exact .inl ⟨s,fun eq => nz ((u z w v g (q.trans (congrArg c eq.symm))).trans eq)⟩
      exact .inr s
    exact h _ _ (fun w g => (y w g).resolve_right (fun eq => v (eq ▸ g))) b.1.1
  intro i
  by_cases u : i = c a
  · rw [u,two]
    have t1 : Many 1 (fun w => w = a) := Part.one (v:=a) rfl
    apply BlockTools.mono _ (BlockTools.addOne z t1 nz)
    intro w g
    have eq : w = a ∨ w = z := Or.symm g
    rcases eq with rfl|rfl
    · exact ⟨.inl ((birthIff.mp b).2 _ m),rfl⟩
    exact ⟨.inr rfl,q⟩
  rw [other i u]
  obtain ⟨w,g,v⟩ := f i
  exact Part.one (v:=w) ⟨.inl g,v⟩
end PartFaces
