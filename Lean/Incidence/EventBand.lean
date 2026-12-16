import EventRollback
import EventHistory

namespace EventBand
open Cone BlockTools EventRollback EventHistory

variable {V : Type} {A D S : V → Prop} {W m : V → V → Nat}
  {k q : Nat} {b g y : V}

-- b is a heavy spoke of the root in the initial graph. Members of A
-- are old dead spokes adjacent to it. W is the weighted link matrix.
structure Star (A D : V → Prop) (m W : V → V → Nat) (k q : Nat) (b : V) : Prop where
  quota : 2 ≤ q ∧ q < k ∧ k ≤ 2*q
  inside : D b
  subset : ∀ a, A a → D a
  light : ∀ a, A a → 1 ≤ W b a
  heavy : ∀ a, A a → q ≤ W a b
  same : ∀ a, A a → q ≤ m a b → k ≤ W a b
  side : ∀ a j, A a → D j → m a j ≤ W a j ∧ m a j ≤ W j a

def Bad (A D : V → Prop) (W : V → V → Nat) (k : Nat) :=
  ∃ a, A a ∧ Core D W k a

theorem singleSide (p : S b) (v : k ≤ W y b) : Enough W k S y :=
  ⟨fun i => (b,i.val),fun i => ⟨p,Nat.lt_of_lt_of_le i.isLt v⟩,
    fun _ _ e => Fin.ext (congrArg Prod.snd e)⟩

theorem twoSides (p : S b) (r : S g) (ne : b ≠ g)
    (v : k ≤ W y b + W y g) : Enough W k S y := by
  let f := fun i : Fin k => if i.val < W y b then (b,i.val) else (g,i.val - W y b)
  refine ⟨f,?_,?_⟩
  · intro i
    unfold f
    split
    · exact ⟨p,by assumption⟩
    · exact ⟨r,show i.val - W y b < W y g by omega⟩
  · intro i j
    unfold f
    split <;> split <;> intro eq
    · exact Fin.ext (congrArg Prod.snd eq)
    · exact (ne (congrArg Prod.fst eq)).elim
    · exact (ne (congrArg Prod.fst eq.symm)).elim
    · have aux : i.val - W y b = j.val - W y b := congrArg Prod.snd eq
      exact Fin.ext (by omega)

theorem hub (s : Star A D m W k q b) (l : large A D m k q g)
    (inc : ∀ z, band A m q g z → S z) : Enough W k S g := by
  obtain ⟨low,mid,_⟩ := s.quota
  apply reserve (by omega)
  exact mono (fun z p => ⟨inc z p,Nat.le_trans low
    (Nat.le_trans p.2 (s.side z g p.1 l.1).2)⟩) l.2

theorem mass (s : Star A D m W k q b)
    (big : Many k (pool A D m k q)) : Bad A D W k := by
  let P := pool A D m k q
  let S := fun z => P z ∨ z = b ∨ large A D m k q z
  have ok : Good D W k S := by
    rintro z (⟨g,l,a,h⟩|rfl|l)
    · refine ⟨s.subset z a,?_⟩
      by_cases e : b = g
      · subst g
        exact singleSide (.inr (.inl rfl)) (s.same z a h)
      have y := s.heavy z a
      have w := (s.side z g a l.1).1
      have u := s.quota.2.2
      exact twoSides (.inr (.inl rfl)) (.inr (.inr l)) e (by omega)
    · refine ⟨s.inside,push (fun y => (y,0)) (fun _ _ e => congrArg Prod.fst e) ?_ big⟩
      rintro a ⟨j,l,t,h⟩
      exact ⟨.inl ⟨j,l,t,h⟩,s.light a t⟩
    · exact ⟨l.1,hub s l (fun a p => .inl ⟨z,l,p⟩)⟩
  obtain ⟨f,h,_⟩ := big
  let i : Fin k := ⟨0, Nat.lt_trans (Nat.zero_lt_of_lt s.quota.1) s.quota.2.1⟩
  obtain ⟨j,l,a,_⟩ := h i
  exact ⟨f i,a,S,ok,.inl (h i)⟩

-- A large band plus one more row whose two contributions suffice.
theorem near (s : Star A D m W k q b) (l : large A D m k q g)
    (a : A y) (miss : ¬pool A D m k q y) (cap : k ≤ q + m y g) : Bad A D W k := by
  obtain ⟨low,mid,high⟩ := s.quota
  obtain ⟨f,h,_⟩ := l.2
  let i : Fin (k-1) := ⟨0,by omega⟩
  by_cases e : b = g
  · subst g
    let S := fun z => z = b ∨ band A m q b z
    have ok : Good D W k S := by
      rintro z (rfl|p)
      · exact ⟨s.inside,hub s l (fun _ x => .inr x)⟩
      · exact ⟨s.subset z p.1,singleSide (.inl rfl) (s.same z p.1 p.2)⟩
    exact ⟨f i,(h i).1,S,ok,.inr (h i)⟩
  let P := fun z => z = y ∨ band A m q g z
  let S := fun z => z = b ∨ z = g ∨ P z
  have many : Many k P := weaken (by omega : k ≤ k-1+1)
    (addOne y l.2 (fun t => miss ⟨g,l,t⟩))
  have pass : ∀ z, P z → A z ∧ k ≤ W z b + W z g := by
    rintro z (rfl|p)
    · exact ⟨a,Nat.le_trans cap (Nat.add_le_add (s.heavy _ a) (s.side _ _ a l.1).1)⟩
    · have e1 := s.heavy _ p.1
      have e2 := Nat.le_trans p.2 (s.side _ _ p.1 l.1).1
      exact ⟨p.1,by omega⟩
  have ok : Good D W k S := by
    rintro z (rfl|rfl|p)
    · exact ⟨s.inside,push (fun z => (z,0)) (fun _ _ t => congrArg Prod.fst t)
        (fun z t => ⟨.inr (.inr t),s.light z (pass _ t).1⟩) many⟩
    · exact ⟨l.1,hub s l (fun _ t => .inr (.inr (.inr t)))⟩
    exact ⟨s.subset z (pass z p).1,twoSides (.inl rfl) (.inr (.inl rfl)) e (pass z p).2⟩
  exact ⟨y,a,S,ok,.inr (.inr (.inl rfl))⟩

theorem read {n : V → V → Nat} {C : Type} {sig : V → C}
    (s : Star A D m W k q b) (f : First A D m n k q sig g y)
    (quiet : ¬ Bad A D W k) :
    k = 2*q ∧ Key A D m k q sig (sig y) g := by
  obtain ⟨low,mid,high⟩ := s.quota
  have small := fun z => quiet (mass s z)
  have miss := (decode (by omega) f small).2.2
  exact boundary (by omega) high f small fun l =>
    Nat.lt_of_not_le (fun cap => quiet (near s l f.row miss cap))

end EventBand
