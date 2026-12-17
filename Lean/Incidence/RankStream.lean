import OverlapPrefix

/- A suspended DFS recognises the past by the first differing child.
   Shortcut membership needs only a local projection and the same
   greedy extension. Finite lists below specify the observable history. -/
namespace RankStream
open DeltaFamily PrefixEnum NetDelta LinkWalk
open Classical
noncomputable section
variable {V T I : Type} {P : Family V} {A U : SetOf V} {D : List V}

def image (P : Family V) (D : List V) (A : SetOf V)
    (rows : Family V) (U : SetOf V) :=
  ∃ X, inside P A X ∧ rows X ∧ greedy P D X = U

theorem recognise (p : hereditary P) (all : ∀ v, v ∈ D) (rows : Family V) :
    image P D A rows U ↔ inside P A (meet U A) ∧ rows (meet U A) ∧
      greedy P D (meet U A) = U := by
  constructor
  · rintro ⟨X,m,z,rfl⟩
    obtain ⟨u,b⟩ := NetDelta.complete p all m.1.1
    rw [← NetRoute.recover p m u.1 b]
    exact ⟨m,z,rfl⟩
  exact fun h => ⟨_,h⟩

theorem distinct (p : hereditary P) (all : ∀ v, v ∈ D)
    (L : List (SetOf V)) (nd : L.Nodup) (localRows : ∀ X ∈ L, inside P A X) :
    (L.map (greedy P D)).Nodup := by
  induction L with
  | nil => simp
  | cons X M ih =>
    obtain ⟨n,g⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    have m := localRows X (by simp)
    refine ⟨?_,ih g (fun Y y => localRows Y (by simp [y]))⟩
    intro t
    obtain ⟨Y,y,e⟩ := List.mem_map.mp t
    have k := localRows Y (by simp [y])
    obtain ⟨u,b⟩ := NetDelta.complete p all m.1.1
    have f := (NetDelta.complete p all k.1.1).2
    rw [e] at f
    exact n ((NetRoute.one p k m u.1 f b) ▸ y)

/-- Child keys may include rejected candidates. Only keys of actual
    leaves appear in the query. The current child has not finished. -/
theorem firstDifference (owner : T → I) (tasks : List I) (active : I)
    (subtree : I → List T) (partialRows : List T)
    (belongs : ∀ i, ∀ x ∈ subtree i, owner x = i)
    (current : ∀ x ∈ partialRows, owner x = active)
    (ordered : active ∉ tasks) (x : T) (valid : x ∈ subtree (owner x)) :
    x ∈ tasks.flatMap subtree ++ partialRows ↔
      (owner x = active ∧ x ∈ partialRows) ∨ (owner x ≠ active ∧ owner x ∈ tasks) := by
  rw [List.mem_append,List.mem_flatMap]
  constructor
  · rintro (⟨i,h,g⟩|h)
    · rw [belongs i x g]
      exact .inr ⟨fun e => ordered (e ▸ h),h⟩
    exact .inl ⟨current x h,h⟩
  rintro (⟨_,h⟩|⟨_,h⟩)
  · exact .inr h
  exact .inl ⟨_,h,valid⟩

def appendNew (past rows : List T) :=
  past ++ EditPacking.pick rows (fun x => x ∉ past)

theorem history (past rows : List T) (x : T) :
    x ∈ appendNew past rows ↔ x ∈ past ∨ x ∈ rows := by
  rw [appendNew,List.mem_append,EditPacking.picked]
  by_cases h : x ∈ past <;> simp [h]

theorem unique {past rows : List T} (p : past.Nodup) (m : rows.Nodup) :
    (appendNew past rows).Nodup := by
  rw [appendNew,List.Nodup, List.pairwise_append]
  exact ⟨p,EditPacking.distinct m,fun _ a _ b e => (EditPacking.picked.mp b).2 (e ▸ a)⟩

theorem paid (past : List T) {rows : List T} (m : rows.Nodup) :
    rows.length ≤ (appendNew past rows).length :=
  EditPacking.size m fun x h => (history past rows x).mpr (.inr h)

inductive record : Nat → Nat → Prop
  | start : record 0 0
  | ordinary {k n t} : record k n → n ≤ t → record k t
  | shortcut {k n t} : record k n → 2*(n+1) ≤ t → record (k+1) t

theorem budget {k n : Nat} (r : record k n) : 2^k ≤ n+1 := by
  induction r with
  | start => simp
  | ordinary _ _ ih => omega
  | shortcut _ _ ih => rw [Nat.pow_succ]; omega

theorem save {k : Nat} {past rows : List T} (r : record k past.length)
    (m : rows.Nodup) (test : 2*(past.length+1) ≤ rows.length) :
    record (k+1) (appendNew past rows).length :=
  .shortcut r (Nat.le_trans test (paid past m))

/-- An unfinished local scan is charged to the preceding completed prefix. -/
theorem nextCost {old fresh outputs b scale candidate : Nat}
    (fit : old ≤ scale * (outputs+1)) (step : fresh ≤ old * b)
    (partialWork : candidate ≤ fresh) :
    candidate ≤ scale * (outputs+1) * b :=
  Nat.le_trans partialWork (Nat.le_trans step (Nat.mul_le_mul_right _ fit))

end
end RankStream
