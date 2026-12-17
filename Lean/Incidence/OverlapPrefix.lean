import OverlapRepair

/- On adjoining one vertex, every new local maximum agrees with an old
   one outside the incident records. Only consecutive tables are needed. -/
namespace OverlapPrefix
open DeltaFamily NetDelta OverlapRepair
variable {V : Type} {H : Family V} {P Q : Family V} {A X : SetOf V}
  {D B : List V} {z : V}

theorem grow (all : ∀ v, v ∈ D) (m : inside (avoids H) (put A z) X)
    (near : z ∈ B) (neighbors : ∀ e, H e → sub e (put A z) → e z → sub e (RankJoin.pts B)) :
    ∃ Y, inside (avoids H) A Y ∧ X ∈ variants B Y := by
  have p := downward H
  have a : sub (drop X z) X := fun _ v => v.1
  have b : sub (drop X z) A :=
    fun v h => (m.1.2 v h.1).resolve_right h.2
  have g : hereditary (fun T => avoids H T ∧ sub T A) :=
    fun T U h u => ⟨p T U h u.1,comp h u.2⟩
  obtain ⟨t,k⟩ := NetDelta.complete g all ⟨p _ _ a m.1.1,b⟩
  let Y := PrefixEnum.greedy (fun T => avoids H T ∧ sub T A) D (drop X z)
  refine ⟨Y,t,reconstruct ?_⟩
  intro v n
  have ne : v ≠ z := fun e => n (e.symm ▸ near)
  refine ⟨fun h => k v ⟨h,ne⟩,fun h => ?_⟩
  have dom : sub (put X v) (put A z) :=
    fun u hu => hu.elim (m.1.2 u) (fun e => .inl (e.symm ▸ t.1.2 v h))
  have f : avoids H (put X v) := by
    intro e he s
    by_cases i : e z
    · have j : ¬e v := fun u => n (neighbors e he (comp s dom) i v u)
      exact m.1.1 e he (fun u hu => (s u hu).resolve_right (fun eq => j (eq ▸ hu)))
    exact t.1.1 e he fun u hu =>
      (s u hu).elim (fun w => k u ⟨w,fun eq => i (eq ▸ hu)⟩) (fun eq => eq.symm ▸ h)
  exact m.2 _ ⟨f,dom⟩ (fun _ w => .inl w) v (.inr rfl)

theorem size (all : ∀ v, v ∈ D) (near : z ∈ B)
    (neighbors : ∀ e, H e → sub e (put A z) → e z → sub e (RankJoin.pts B))
    (L M : List (SetOf V)) (old : ∀ Y, inside (avoids H) A Y → Y ∈ L)
    (new : ∀ X ∈ M, inside (avoids H) (put A z) X) (nd : M.Nodup) :
    M.length ≤ L.length * 2^B.length := by
  refine Nat.le_trans (EditPacking.size (R:=L.flatMap (variants B)) nd ?_)
    (EditPacking.upper _ (fun y _ => Nat.le_of_eq (capacity B y)))
  intro X hx
  obtain ⟨Y,t,u⟩ := grow all (new X hx) near neighbors
  exact List.mem_flatMap.mpr ⟨Y,old Y t,u⟩

theorem report (p : hereditary P) (all : ∀ v, v ∈ D) (m : inside P A X)
    (n : ¬maximal Q (PrefixEnum.greedy P D X)) :
    change P Q (PrefixEnum.greedy P D X) ∧
      X = LinkWalk.meet (PrefixEnum.greedy P D X) A := by
  obtain ⟨u,b⟩ := NetDelta.complete p all m.1.1
  exact ⟨⟨u,n⟩,NetRoute.recover p m u.1 b⟩

theorem last (p : hereditary P) (q : hereditary Q) (all : ∀ v, v ∈ D)
    (m : change P Q X) (a : Q X) :
    ∃ T, direct Q P T ∧ inside P T X ∧ PrefixEnum.greedy P D X = X := by
  have b := NetDelta.generate q all m a
  obtain ⟨u,s⟩ := NetDelta.complete p all m.1.1
  exact ⟨_,b.1,b.2.1,antisym (m.1.2 _ u.1 s) s⟩

theorem absorb (F small near actual C L B : Nat)
    (split : F ≤ small + near + actual)
    (rare : 2 * small ≤ F) (localBound : near ≤ C * B) (reported : actual ≤ L) :
    F ≤ 2 * (C * B + L) := by omega
end OverlapPrefix
