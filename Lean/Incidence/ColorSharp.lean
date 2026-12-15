import ColorCharge

namespace ColorLayer
open DeltaFamily ColorCount Mass
open scoped Classical
variable {V I J : Type} {P : Family V} {E X F : SetOf V}
  {M : Model V I J} {L : List (SetOf V)} {q p : Nat} {x y z w : V} {i : I}

/-- Each slot has a first payment. Every non-thin slot has another one. -/
theorem payments (a : Layout M P E L q) (b : Least M P E L X) (v : varies M P L X w) :
    2 + 2*q ≤ L.length + num M.D (fun y => slot M E X (M.c w) y ∧ thin M E X (M.c w) L y) := by
  let S := slot M E X (M.c w)
  let T := fun y => S y ∧ thin M E X (M.c w) L y
  let R := pays M E X (M.c w)
  have h (y) (s : S y) : ∃ F ∈ L, R y F := by
    obtain ⟨F,m,f,_⟩ := expose a b v s
    exact ⟨F,m,f.paysFor⟩
  let f (y) := if t : S y then Classical.choose (h y t) else X
  have r (y) (s : S y) : f y ∈ L ∧ R y (f y) := by
    simp only [f,dif_pos s]
    exact Classical.choose_spec (h y s)
  let A := fun F => ∃ y, S y ∧ R y F ∧ F = f y
  let B := fun F => ∃ y, S y ∧ R y F ∧ F ≠ f y
  have l : num M.D S ≤ num L A := by
    apply pack a.d.nd R
    · exact fun y s => ⟨_,(r y s).1,⟨y,s,(r y s).2,rfl⟩,(r y s).2⟩
    exact fun _ _ _ s t h g => pays.unique a.d s t h g
  have g : num M.D (FaceCount.rest S T) ≤ num L B := by
    apply pack a.d.nd R
    · rintro y ⟨s,n⟩
      apply Classical.byContradiction
      intro no
      apply n
      have eq : ∀ F ∈ L, R y F → F = f y :=
        fun F m t => Classical.byContradiction fun e => no ⟨F,m,⟨y,s,t,e⟩,t⟩
      exact ⟨s,fun F m G k u j => (eq F m u).trans (eq G k j).symm⟩
    exact fun _ _ _ s t h g => pays.unique a.d s.1 t.1 h g
  have e : num L A + num L B ≤ num L (fun F => ¬sub X F) := by
    apply Mass.disj
    · rintro F _ ⟨x,s,u,t⟩ ⟨y,l,j,k⟩
      exact k (pays.unique a.d s l u j ▸ t)
    · rintro F _ ⟨x,s,u,_⟩ j
      exact u.1 (j _ s.1.1)
    · rintro F _ ⟨x,s,u,_⟩ j
      exact u.1 (j _ s.1.1)
  have c : num L (sub X) + num L (fun F => ¬sub X F) ≤ num L (fun _ => True) :=
    Mass.disj L (fun _ _ t n => n t) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  rw [fullMass _ (fun _ _ => trivial)] at c
  have d := FaceCount.splitSize M.D (show sub T S from fun _ t => t.1)
  have u : q ≤ num M.D S := slots a b v.1 v.outside
  have := twoThrough a b
  change 2 + 2*q ≤ L.length + num M.D T
  omega

def absent (M : Model V I J) (E X : SetOf V) (i : I) (L : List (SetOf V)) (y z : V) :=
  ∀ F ∈ L, pays M E X i y F → ¬F z

theorem sameType (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) (v : varies M P L X w)
    (r : slot M E X (M.c w) y) (u : used M P X z) (n : ¬X z)
    (m : absent M E X (M.c w) L y z) : M.c z = M.c w := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,s,h⟩ := vacant a b small v u n ne
  have d : x ≠ y := fun e => ne (s.2.symm.trans ((congrArg M.c e).trans r.2))
  obtain ⟨F,l,t,k⟩ := second a b small v s u n (fun G g f => (h G g f).elim)
    r d (fun e => (ne e).elim)
  exact m F l t k

theorem absentUnique (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) (v : varies M P L X w)
    (u : X z ∨ used M P X z) (s : slot M E X (M.c w) x) (r : slot M E X (M.c w) y)
    (m : absent M E X (M.c w) L x z) (t : absent M E X (M.c w) L y z) : x = y := by
  by_cases n : X z
  · obtain ⟨F,l,f,_⟩ := expose a b v s
    obtain ⟨G,k,g,_⟩ := expose a b v r
    have e : z = x := Classical.byContradiction fun d => m F l f.paysFor (f.2 _ ⟨n,d⟩)
    have h : z = y := Classical.byContradiction fun d => t G k g.paysFor (g.2 _ ⟨n,d⟩)
    exact e.symm.trans h
  have h := u.resolve_left n
  have c := sameType a b small v r h n t
  apply Classical.byContradiction
  intro diff
  rcases Nat.le_total (M.D.idxOf x) (M.D.idxOf y) with l|l
  · obtain ⟨F,k,g,f⟩ := second a b small v (x:=x) (by rw [c]; exact s) h n
      (fun F i j => m F i j.paysFor) r diff (fun _ => l)
    exact t F k g f
  obtain ⟨F,k,g,f⟩ := second a b small v (x:=y) (by rw [c]; exact r) h n
    (fun F i j => t F i j.paysFor) s (Ne.symm diff) (fun _ => l)
  exact m F k g f

theorem absentFixed (a : Layout M P E L q) (b : Least M P E L X)
    (small : L.length < 2*q+2) (v : varies M P L X w)
    (r : slot M E X (M.c w) y)
    (t : absent M E X (M.c w) L y z) : ¬varies M P L X z := by
  intro j
  have c := sameType a b small v r j.1 j.outside t
  obtain ⟨F,k,g,h⟩ := expose a b j (x:=y) (by rw [c]; exact r)
  exact t F k g.paysFor h

/-- At least two varying vertices occur in the obstruction. Each thin
    slot needs a distinct other vertex. -/
theorem sharpCount (a : Layout M P E L q) (b : Least M P E L X)
    (rank : rankAtMost P p) (hp : 2 ≤ p) :
    2*q+4 ≤ L.length+p := by
  by_cases small : L.length < 2*q+2
  case neg => omega
  obtain ⟨Z,le,u,no⟩ := rank _ (notTogether a b)
  obtain ⟨F,m,i⟩ := through a b
  obtain ⟨w,k,n⟩ := no F ((a.cover _).mpr m).1.1
  have v : varies M P L X w := ⟨(u w k).resolve_left (fun t => n (i _ t)),F,m,i,n⟩
  obtain ⟨j,W,l,g,e⟩ := v.1
  obtain ⟨r,h⟩ := NetDelta.complete a.h a.d.all g.1
  have o := comp l h
  obtain ⟨z,t,y⟩ := no _ r.1
  have f : varies M P L X z := ⟨(u z t).resolve_left (fun d => y (o _ d)),_,
    (a.cover _).mp (birthIff.mpr ⟨r,comp b.bad.2.1 o⟩),o,y⟩
  have diff : z ≠ w := fun d => y (d.symm ▸ h _ e)
  let A := varies M P L X
  have two : 2 ≤ num Z A := by
    have first := Mass.one (P:=fun a => A a ∧ a ≠ w) t ⟨f,diff⟩
    exact Nat.le_trans (Nat.succ_le_succ first)
      (Mass.strict k v (fun j => j.2 rfl) (fun _ _ p => p.1))
  have count : num Z A + num Z (fun x => ¬A x) ≤ num Z (fun _ => True) :=
    Mass.disj Z (fun _ _ j d => d j) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  rw [fullMass _ (fun _ _ => trivial)] at count
  have bound : num M.D (fun x => slot M E X (M.c w) x ∧ thin M E X (M.c w) L x) ≤
      num Z (fun x => ¬A x) := by
    apply pack a.d.nd (fun x z => z ∈ Z ∧ absent M E X (M.c w) L x z)
    · rintro x ⟨s,c⟩
      obtain ⟨G,l,j,_⟩ := expose a b v s
      obtain ⟨z,d,f⟩ := no G ((a.cover G).mpr l).1.1
      have n : absent M E X (M.c w) L x z := by
        intro T m p
        rw [c T m G l p j.paysFor]
        exact f
      exact ⟨z,d,absentFixed a b small v s n,d,n⟩
    · intro x y z s r h d
      exact absentUnique a b small v (u _ h.1) s.1 r.1 h.2 d.2
  have := payments a b v
  omega
/-- Exact uniform-rank budget on the freezing side. Both the rank bound
    and the descent bound apply, so take the larger of the two. -/
theorem sharpFresh (a : Layout M P E L q) (rank : rankAtMost P p) (hp : 2 ≤ p)
    (rs : ∀ j i, M.r i ≤ M.s j i)
    (few : L.length < q+2+(q+2-p)) (e : sub E X) :
    live M P X ↔ seed M P E X := by
  by_cases lo : L.length ≤ q+1
  · have c : budget M E L.length := by
      intro j i t
      have := a.low j i t
      omega
    exact fresh a.h a.d a.cover (small a.d a.h rs a.cover c) e
  refine ⟨fun h => Classical.byContradiction fun bad => ?_,forced a.d a.h⟩
  obtain ⟨Y,b⟩ := minimize L (show missed M P E X from ⟨h,e,bad⟩)
  have := sharpCount a b rank hp
  omega

theorem sharpRule (a : Layout M P E L q) (rank : rankAtMost P p) (hp : 2 ≤ p)
    (rs : ∀ j i, M.r i ≤ M.s j i)
    (few : L.length < q+2+(q+2-p)) (cost : editedBudget M E L.length) :
    direct M P E := by
  intro j W X g e n x
  obtain ⟨Y,o,t,v,f⟩ := replaceEdited a.h a.d a.cover cost rs g.1 g.2.1 e x n
  obtain ⟨_,F,b,i,c⟩ := (sharpFresh a rank hp rs few o).mp (g.2.2 Y v t)
  have l := f F b i
  exact ⟨n,F,b,l,move a.d v n i l (less (reflSub _)) c⟩

theorem sharpBarrier (a : Layout M P E L q) (rank : rankAtMost P p) (hp : 2 ≤ p)
    (rs : ∀ j i, M.r i ≤ M.s j i)
    (few : L.length < q+2+(q+2-p)) (cost : editedBudget M E L.length)
    (safe : replaces M.c P E) (x : old P E X) :
    live M P X ↔ live M (old P E) X :=
  freeze a.h a.d (sharpRule a rank hp rs few cost) (replacement a.d safe) x

end ColorLayer
