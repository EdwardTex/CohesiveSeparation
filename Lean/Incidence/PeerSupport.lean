import TotalBand

namespace PeerSupport
open RecipeCap

variable {A : Type} {F : Bag A → Prop} {L : List A} {u v : Bag A} {a : A} {p T : Nat}

def used (F : Bag A → Prop) (a : A) :=
  ∃ v, minimal F v ∧ 0 < v a

theorem transfer (all : ∀ i, i ∈ L) (mon : mono F)
    (h : F v) (keep : ∀ i, used F i → v i ≤ u i) : F u := by
  obtain ⟨w,m,k⟩ := basis L all h
  apply mon w u m.1
  intro i
  by_cases z : 0 < w i
  · exact Nat.le_trans (k i) (keep i ⟨w,m,z⟩)
  omega

theorem depends (all : ∀ i, i ∈ L) (mon : mono F)
    (agree : ∀ i, used F i → v i = u i) : F v ↔ F u :=
  ⟨fun h => transfer all mon h (fun i d => Nat.le_of_eq (agree i d)),
   fun h => transfer all mon h (fun i d => Nat.le_of_eq (agree i d).symm)⟩

theorem pivotal (all : ∀ i, i ∈ L) (mon : mono F) :
    used F a ↔ ∃ v u, F v ∧ ¬F u ∧ (∀ i, i ≠ a → v i = u i) := by
  classical
  constructor
  · rintro ⟨w,m,pos⟩
    let z : Bag A := fun i => if i = a then 0 else w i
    have down : sub z w := by intro i; unfold z; split <;> omega
    refine ⟨w,z,m.1,?_,fun i ne => by simp [z,ne]⟩
    intro h
    have hh := m.2 z h down a
    simp [z] at hh
    omega
  rintro ⟨w,z,yes,no,eq⟩
  apply Classical.byContradiction
  intro h
  exact no (transfer all mon yes fun i hi => Nat.le_of_eq (eq i (fun same => h (same ▸ hi))))

def total (L : List A) (T : Nat) (F : Bag A → Prop) (v : Bag A) :=
  F v ∧ T ≤ mass L v

-- A strict total can be filled exactly with copies of any prescribed recipe.
theorem strictTotal [DecidableEq A] (all : ∀ i, i ∈ L) (nd : L.Nodup)
    (mon : mono F) (ok : F u) (small : mass L u < T) (r : A) :
    used (total L T F) r := by
  let d := T - mass L u
  let z := TotalBand.add u r d
  have weight : mass L z = mass L u + d := TotalBand.increase d (all r) nd
  have ge : sub u z := by intro i; simp only [z,TotalBand.add]; split <;> omega
  have exactWeight : mass L z = T := by unfold d at weight; omega
  refine ⟨z,⟨⟨mon _ _ ok ge,Nat.le_of_eq exactWeight.symm⟩,?_⟩,?_⟩
  · intro w good le i
    have := gap L (all i) le
    have := good.2
    omega
  have pos : 0 < d := Nat.sub_pos_of_lt small
  simpa [z,TotalBand.add] using (Nat.lt_of_lt_of_le pos (Nat.le_add_left d (u r)))

theorem packing (limit : ∀ i, i ∈ L → v i ≤ p) : mass L v ≤ L.length * p := by
  induction L with
  | nil => simp [mass]
  | cons i l ih =>
    have h := ih (fun j hj => limit j (List.mem_cons_of_mem i hj))
    have k := limit i (by simp)
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

-- Pairs outside the closed alphabet are absent from a minimal bag.
theorem restrictMass (L : List A) (keep : A → Bool)
    (h : ∀ i, 0 < v i → keep i = true) : mass L v = mass (L.filter keep) v := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    cases e : keep i with
    | false =>
      have zero : v i = 0 := by
        have neg : ¬ 0 < v i := fun k => by simpa [e] using h i k
        omega
      simp [List.filter,e,mass,zero] at *
      exact ih
    | true =>
      simp [List.filter,e,mass] at *
      exact ih

theorem budget (m : minimal (total L T F) v)
    (small : bounded (total L T F) p) (keep : A → Bool)
    (support : ∀ i, used (total L T F) i → keep i = true) :
    T ≤ (L.filter keep).length * p := by
  have eq := restrictMass (v:=v) L keep (fun i h => support i ⟨v,m,h⟩)
  have t := m.1.2
  rw [eq] at t
  exact Nat.le_trans t (packing fun i _ => small v m i)

-- Lists describe the recipes paying each role.
def quotas {I : Type} (rows : I → List A) (k : I → Nat) (w : Bag A) :=
  ∀ j, k j ≤ mass (rows j) w

theorem single (m : a ∈ L) (w : Bag A) : w a ≤ mass L w := by
  induction L with
  | nil => contradiction
  | cons i l ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp m with h|h
    · subst i; omega
    have := ih h
    omega

theorem unchanged (m : a ∉ L) (same : ∀ i, i ≠ a → u i = v i) :
    mass L u = mass L v := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at m
    simp only [mass,List.map_cons,List.sum_cons] at *
    rw [same i (Ne.symm m.1),ih m.2]

theorem capTotal {I : Type} {rows : I → List A} {k : I → Nat}
    (all : ∀ i, i ∈ L) (positive : ∀ j, 0 < k j) (low : ∀ j, k j < T)
    (miss : ∀ i, ∃ j, i ∉ rows j) :
    bounded (total L T (quotas rows k)) (T-1) := by
  classical
  intro w m i
  by_cases le : w i ≤ T-1
  · exact le
  let z : Bag A := fun a => if a = i then T-1 else w a
  have same : ∀ a, a ≠ i → z a = w a := by intro a ne; simp [z,ne]
  have zi : z i = T-1 := by simp [z]
  have down : sub z w := by intro a; unfold z; split <;> first | omega | subst a; omega
  have pay : quotas rows k z := by
    intro j
    by_cases h : i ∈ rows j
    · have := single h z
      have := low j
      omega
    rw [unchanged h same]
    exact m.1.1 j
  obtain ⟨j,h⟩ := miss i
  let rest : Bag A := fun a => if a = i then 0 else z a
  have existsPaid : ∃ a, 0 < rest a := by
    apply Classical.byContradiction
    intro no
    have zero : mass (rows j) rest = 0 := by
      have zz : ∀ x, rest x = 0 := fun x => Nat.eq_zero_of_not_pos (fun p => no ⟨x,p⟩)
      suffices ∀ l, mass l rest = 0 from this _
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp [mass,zz] at *; exact ih
    rw [unchanged (v:=z) h (fun a ne => by simp [rest,ne])] at zero
    have := positive j
    have := pay j
    omega
  obtain ⟨a,pos⟩ := existsPaid
  have restLe : sub rest z := by intro a; unfold rest; split <;> omega
  have g := gap L (all i) restLe
  have r : rest i = 0 := by simp [rest]
  have := single (all a) rest
  have weight : T ≤ mass L z := by omega
  have := m.2 z ⟨pay,weight⟩ down i
  omega

end PeerSupport
