import Pivot
namespace FivePoint
open Pivot
open scoped Classical
variable {V : Type}
abbrev Family (V : Type) := List (V → Prop)
def full (_ : V) : Prop := True
def Cap (G : Graph V) (U : V → Prop) (k : Nat) : Prop :=
  ∀ L : Family V, L.Nodup → (∀ S ∈ L, MIS G U S) → L.length ≤ k

-- A projection into a smaller graph gives a cardinality bound.
theorem project {G : Graph V} {U : V → Prop} {k : Nat}
    {L : Family V} (nd : L.Nodup) (cap : Cap G U k)
    (f : (V → Prop) → (V → Prop))
    (ok : ∀ S ∈ L, MIS G U (f S))
    (inj : ∀ S ∈ L, ∀ T ∈ L, f S = f T → S = T) : L.length ≤ k := by
  have d : (L.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy ne e => ne (inj x hx y hy e)) nd
  rw [← List.length_map (f := f)]
  apply cap _ d
  intro T t
  obtain ⟨S,m,rfl⟩ := List.mem_map.mp t
  exact ok S m

-- Two maximal independent sets agreeing outside one vertex agree everywhere.
theorem unique {G : Graph V} {S T : V → Prop} (g : Simple G)
    (s : MIS G full S) (t : MIS G full T) {x : V}
    (e : drop x S = drop x T) : S = T := by
  have off : ∀ z, z ≠ x → (S z ↔ T z) := by
    intro z hz
    have h := congrFun e z
    simpa [drop,hz] using h
  funext z; apply propext
  by_cases h : z = x
  · subst z
    constructor
    · intro hx
      rcases t.2.2 x trivial with a|⟨w,m,b⟩
      · exact a
      · have ne : w ≠ x := by rintro rfl; exact g.loop _ b
        exact (s.2.1 x w hx ((off w ne).mpr m) b).elim
    · intro hx
      rcases s.2.2 x trivial with a|⟨w,m,b⟩
      · exact a
      · have ne : w ≠ x := by rintro rfl; exact g.loop _ b
        exact (t.2.1 x w hx ((off w ne).mp m) b).elim
  exact off z h

def Redundant (G : Graph V) (x : V) : Prop :=
  ∀ z, G z x → ∃ y, y ≠ x ∧ G z y ∧ ∀ w, G y w → G x w

theorem shrink {G : Graph V} {x : V} {S : V → Prop}
    (red : Redundant G x) (s : MIS G full S) :
    MIS G (fun z => z ≠ x) (drop x S) := by
  refine ⟨fun _ m => m.2,fun u v a b => s.2.1 u v a.1 b.1,?_⟩
  intro z ne
  rcases s.2.2 z trivial with a|⟨w,m,b⟩
  · exact .inl ⟨a,ne⟩
  by_cases e : w = x
  · subst w
    obtain ⟨y,k,f,i⟩ := red z b
    rcases s.2.2 y trivial with a|⟨v,t,c⟩
    · exact .inr ⟨y,⟨a,k⟩,f⟩
    · exact (s.2.1 x v m t (i v c)).elim
  exact .inr ⟨w,⟨m,e⟩,b⟩

-- If the MIS count exceeds the (n-1)-vertex cap, distinct endpoints
-- have distinct neighbours. For a nonedge these give four exclusions.
theorem neighbours {G : Graph V} (g : Simple G) (nr : ∀ x, ¬ Redundant G x)
    {x y : V} (ne : x ≠ y) : ∃ z w, G x z ∧ G y w ∧ z ≠ w := by
  apply Classical.byContradiction
  intro bad
  have same : ∀ z w, G x z → G y w → z = w :=
    fun z w a b => Classical.byContradiction fun h => bad ⟨z,w,a,b,h⟩
  have hy : ∃ w, G y w := by
    apply Classical.byContradiction; intro f
    exact nr y fun z a => (f ⟨z,g.sym _ _ a⟩).elim
  obtain ⟨w,b⟩ := hy
  apply nr x
  intro z a
  have r := g.sym _ _ a
  refine ⟨y,Ne.symm ne,?_,?_⟩
  · rw [same z w r b]; exact g.sym _ _ b
  · intro v c
    rw [← same z v r c]; exact r

def ExcludesFour (U : V → Prop) : Prop :=
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ¬U a ∧ ¬U b ∧ ¬U c ∧ ¬U d

theorem pairBound {G : Graph V} (g : Simple G) (nr : ∀ x, ¬ Redundant G x)
    {k : Nat} (cap : ∀ U, ExcludesFour U → Cap G U k)
    {x y : V} (ne : x ≠ y) (non : ¬ G x y)
    {L : Family V} (nd : L.Nodup) (ls : ∀ S ∈ L, MIS G full S ∧ S x ∧ S y) :
    L.length ≤ k := by
  obtain ⟨z,w,a,b,h⟩ := neighbours g nr ne
  let U := Away G (Away G full x) y
  have q : ExcludesFour U := by
    refine ⟨x,y,z,w,ne,?_,?_,?_,?_,h,?_,?_,?_,?_⟩
    · rintro rfl; exact g.loop _ a
    · rintro rfl; exact non (g.sym _ _ b)
    · rintro rfl; exact non a
    · rintro rfl; exact g.loop _ b
    · exact fun m => m.1.2.1 rfl
    · exact fun m => m.2.1 rfl
    · exact fun m => m.1.2.2 a
    · exact fun m => m.2.2 b
  apply project nd (cap U q) (fun S => drop y (drop x S))
  · intro S m
    obtain ⟨s,u,v⟩ := ls S m
    exact remove g ⟨v,Ne.symm ne⟩ (remove g u s)
  · intro S s T t e
    obtain ⟨_,u,v⟩ := ls S s
    obtain ⟨_,i,j⟩ := ls T t
    exact injective u i (injective ⟨v,Ne.symm ne⟩ ⟨j,Ne.symm ne⟩ e)

theorem partition (L : Family V) (p : (V → Prop) → Bool) :
    L.length = (L.filter p).length + (L.filter (fun z => !(p z))).length := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [List.filter_cons,h] <;> omega

def Updated (A B : Graph V) (E : List (V × V)) :=
  (∀ u v, A u v → B u v) ∧
  (∀ e ∈ E, e.1 ≠ e.2 ∧ ¬ A e.1 e.2) ∧
  (∀ u v, B u v → ¬A u v → (u,v) ∈ E ∨ (v,u) ∈ E)

theorem hit {A B : Graph V} {E : List (V × V)} (u : Updated A B E)
    {S : V → Prop} (a : MIS A full S) (b : ¬ MIS B full S) :
    ∃ e ∈ E, S e.1 ∧ S e.2 := by
  apply Classical.byContradiction; intro no
  apply b
  refine ⟨a.1,?_,?_⟩
  · intro x y sx sy h
    rcases u.2.2 x y h (a.2.1 x y sx sy) with m|m
    · exact no ⟨(x,y),m,sx,sy⟩
    · exact no ⟨(y,x),m,sy,sx⟩
  · intro x hx
    rcases a.2.2 x hx with s|⟨w,m,h⟩
    · exact .inl s
    · exact .inr ⟨w,m,u.1 x w h⟩

theorem cover {G : Graph V} (g : Simple G) (nr : ∀ x, ¬ Redundant G x)
    {k : Nat} (cap : ∀ U, ExcludesFour U → Cap G U k)
    (E : List (V × V)) (valid : ∀ e ∈ E, e.1 ≠ e.2 ∧ ¬ G e.1 e.2)
    (L : Family V) (nd : L.Nodup)
    (ls : ∀ S ∈ L, MIS G full S ∧ ∃ e ∈ E, S e.1 ∧ S e.2) :
    L.length ≤ E.length * k := by
  induction E generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons s l => have := (ls s (by simp)).2; simp at this
  | cons e es ih =>
    let p := fun S : V → Prop => decide (S e.1 ∧ S e.2)
    obtain ⟨ne,non⟩ := valid e (by simp)
    have u : (L.filter p).length ≤ k := by
      apply pairBound g nr cap ne non (nd.sublist List.filter_sublist)
      intro S m
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      exact ⟨(ls S a).1,of_decide_eq_true b⟩
    have v : (L.filter (fun S => !(p S))).length ≤ es.length * k := by
      apply ih (fun f m => valid f (List.mem_cons_of_mem _ m)) _ (nd.sublist List.filter_sublist)
      intro S m
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      obtain ⟨s,f,mf,h⟩ := ls S a
      refine ⟨s,f,?_,h⟩
      rcases List.mem_cons.mp mf with rfl|m
      · simp [p,h] at b
      exact m
    rw [List.length_cons,Nat.succ_mul]
    have w := partition L p
    omega

-- Only the ordinary single-graph Moon–Moser bounds are required.
theorem dichotomy {A B : Graph V} (g : Simple A) {E : List (V × V)}
    (u : Updated A B E) {k l : Nat} (small : ∀ x, Cap A (fun z => z ≠ x) l)
    (four : ∀ U, ExcludesFour U → Cap A U k) :
    Cap A full l ∨ ∀ L : Family V, L.Nodup →
      (∀ S ∈ L, MIS A full S ∧ ¬ MIS B full S) → L.length ≤ E.length * k := by
  by_cases h : ∃ x, Redundant A x
  · left
    obtain ⟨x,r⟩ := h
    intro L nd m
    apply project nd (small x) (drop x)
    · exact fun S s => shrink r (m S s)
    · exact fun S s T t e => unique g (m S s) (m T t) e
  · right
    intro L nd m
    apply cover g (fun x r => h ⟨x,r⟩) four E u.2.1 L nd
    exact fun S s => ⟨(m S s).1,hit u (m S s).1 (m S s).2⟩

#print axioms dichotomy
end FivePoint

namespace FivePoint
open Pivot
variable {V : Type} {A B : Graph V} {E : List (V × V)}
-- Bounds for two disjoint sides of the symmetric difference. Lists
-- need only be duplicate-free subfamilies, not complete enumerations.
structure Diff (A B : Graph V) (L R : Family V) : Prop where
  left : L.Nodup
  right : R.Nodup
  new : ∀ S ∈ L, MIS A full S ∧ ¬ MIS B full S
  gone : ∀ S ∈ R, MIS B full S ∧ ¬ MIS A full S

theorem newCount {l k : Nat} (g : Simple A) (u : Updated A B E)
    (small : ∀ x, Cap A (fun z => z ≠ x) l)
    (four : ∀ U, ExcludesFour U → Cap A U k)
    {L R : Family V} (d : Diff A B L R) :
    L.length ≤ l ∨ L.length ≤ E.length*k := by
  rcases dichotomy g u small four with a|b
  · exact Or.inl (a L d.left fun S m => (d.new S m).1)
  · exact Or.inr (b L d.left d.new)

-- n = 3s or 3s+2, 2 or 3 insertions. Only single-graph caps.
theorem three02 {l k m : Nat} (g : Simple A) (u : Updated A B E)
    (small : ∀ x, Cap A (fun z => z ≠ x) l)
    (four : ∀ U, ExcludesFour U → Cap A U k)
    (old : Cap B full m) (h : 3*l ≤ 2*m) (i : 9*k ≤ 2*m) (b : E.length ≤ 3)
    {L R : Family V} (d : Diff A B L R) :
    3*(L.length+R.length) ≤ 5*m := by
  have z := newCount g u small four d
  have r := old R d.right fun S a => (d.gone S a).1
  have k3 := Nat.mul_le_mul_right k b
  omega

-- n = 3s+1, 3 insertions.
theorem three1 {l k m : Nat} (g : Simple A) (u : Updated A B E)
    (small : ∀ x, Cap A (fun z => z ≠ x) l)
    (four : ∀ U, ExcludesFour U → Cap A U k)
    (old : Cap B full m) (h : 4*l ≤ 3*m) (i : 4*k ≤ m) (b : E.length ≤ 3)
    {L R : Family V} (d : Diff A B L R) :
    4*(L.length+R.length) ≤ 7*m := by
  have z := newCount g u small four d
  have r := old R d.right fun S a => (d.gone S a).1
  have k3 := Nat.mul_le_mul_right k b
  omega

-- n = 3s+1, 2 insertions. Extra hypothesis from Jin–Li and
-- the explicit analysis of edge loss in an extremal B.
theorem two1 {l k m : Nat} (g : Simple A) (u : Updated A B E)
    (small : ∀ x, Cap A (fun z => z ≠ x) l)
    (four : ∀ U, ExcludesFour U → Cap A U k)
    (old : Cap B full m) (h : 4*l ≤ 3*m) (i : 4*k ≤ m) (b : E.length ≤ 2)
    {L R : Family V} (d : Diff A B L R)
    (gap : 12 * R.length ≤ 11*m ∨ 3 * L.length ≤ 2*m) :
    3*(L.length+R.length) ≤ 5*m := by
  have z := newCount g u small four d
  have r := old R d.right fun S a => (d.gone S a).1
  have k2 := Nat.mul_le_mul_right k b
  omega

-- n = 3s+2, 4 or 5 insertions. Inputs encode the three packing cases.
theorem five2 {p q c m z b : Nat} (budget : b ≤ 5) (overlap : c ≤ p)
    (pack : (9*p ≤ 8*m ∧ 9*q ≤ 8*m) ∨
            (q = m ∧ 3*p ≤ 2*m) ∨
            (p = m ∧ q ≤ m ∧ p-c ≤ b*z ∧ 6*z ≤ m)) :
    9*(p+q-2*c) ≤ 16*m := by
  have := Nat.mul_le_mul_right z budget
  omega

#print axioms three02
#print axioms three1
#print axioms two1
#print axioms five2
end FivePoint
