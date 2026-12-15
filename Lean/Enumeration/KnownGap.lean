import RankJoin

namespace KnownGap
open DeltaFamily PrefixEnum LinkWalk RankJoin
variable {V : Type} {P : Family V} {S T A : SetOf V}
  {D : List V} {K : List (SetOf V)}

def uncovered (K : List (SetOf V)) (A : SetOf V) :=
  ∀ U ∈ K, ¬sub A U

/-- If all local steps out of the supplied solutions are covered,
    grow the intersection with an arbitrary target while staying in K. -/
theorem gap (h : hereditary P) (all : ∀ x, x ∈ D)
    (sound : ∀ U ∈ K, maximal P U) (root : S ∈ K)
    (m : maximal P T) (missing : T ∉ K) :
    ∃ U ∈ K, ∃ x A, ¬U x ∧ localNode P U x A ∧ uncovered K A := by
  classical
  apply Classical.byContradiction
  intro no
  have walk : ∀ L : List V, ∃ U ∈ K, ∀ x ∈ L, T x → U x := by
    intro L
    induction L with
    | nil => exact ⟨S,root,by simp⟩
    | cons x L ih =>
      obtain ⟨U,k,s⟩ := ih
      by_cases e : T x → U x
      · refine ⟨U,k,?_⟩
        intro y i p
        rcases List.mem_cons.mp i with rfl|i
        · exact e p
        exact s y i p
      have u : T x := Classical.byContradiction fun n => e (fun t => (n t).elim)
      let R : Family V := fun A => P A ∧ sub A (put U x)
      have y : hereditary R := fun _ _ f b => ⟨h _ _ f b.1,comp f b.2⟩
      have t : R (put (meet U T) x) :=
        ⟨h _ _ (fun v p => p.elim And.right (fun d => d.symm ▸ u)) m.1,
        fun _ p => p.imp_left And.left⟩
      let A := greedy R D (put (meet U T) x)
      obtain ⟨l,j⟩ := NetDelta.complete y all t
      have n : ¬U x := fun p => e fun _ => p
      have z : ∃ B ∈ K, sub A B := by
        apply Classical.byContradiction
        intro none
        exact no ⟨U,k,x,A,n,l,fun B b t => none ⟨B,b,t⟩⟩
      obtain ⟨B,b,i⟩ := z
      refine ⟨B,b,?_⟩
      exact fun y t p => i y (j y ((List.mem_cons.mp t).symm.imp_left fun f => ⟨s y f p,p⟩))
  obtain ⟨U,k,s⟩ := walk D
  have e : sub T U := fun x t => s x (all x) t
  exact missing ((antisym e (m.2 U (sound U k).1 e)).symm ▸ k)

theorem witness (m : maximal P T) (sound : ∀ U ∈ K, maximal P U) (n : T ∉ K) :
    ∃ L : List V, L.length ≤ K.length ∧ sub (pts L) T ∧ uncovered K (pts L) := by
  classical
  induction K with
  | nil => exact ⟨[],by simp [sub,pts,uncovered]⟩
  | cons U K ih =>
    have d : T ≠ U := fun e => n (List.mem_cons.mpr (.inl e))
    have g : T ∉ K := fun p => n (List.mem_cons_of_mem _ p)
    have a := sound U (by simp)
    have ex : ∃ v, T v ∧ ¬U v := by
      apply Classical.byContradiction
      intro none
      have i : sub T U := fun x z => Classical.byContradiction fun q => none ⟨x,z,q⟩
      exact d (antisym i (m.2 U a.1 i))
    obtain ⟨v,t,j⟩ := ex
    obtain ⟨L,b,p,u⟩ := ih (fun _ l => sound _ (List.mem_cons_of_mem _ l)) g
    refine ⟨v::L,by simpa using b,?_,?_⟩
    · intro x z
      rcases List.mem_cons.mp z with rfl|z
      · exact t
      exact p x z
    intro B k i
    rcases List.mem_cons.mp k with rfl|k
    · exact j (i _ (by simp [pts]))
    exact u B k (fun _ z => i _ (List.mem_cons_of_mem _ z))

theorem unique (h : hereditary P) (all : ∀ x, x ∈ D) (m : maximal P T)
    (b : sub A T) (u : ∀ U, maximal P U → sub A U → U = T) :
    T = fun x => P (put A x) := by
  apply antisym
  · exact fun x t => h _ _ (fun y z => z.elim (b y) (fun e => e.symm ▸ t)) m.1
  intro x p
  obtain ⟨g,s⟩ := NetDelta.complete h all p
  exact u _ g (fun _ z => s _ (.inl z)) ▸ s _ (.inr rfl)
end KnownGap
