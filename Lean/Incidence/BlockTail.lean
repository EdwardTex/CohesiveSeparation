import OverlapSelect

/- Test a family of independent residual obstructions. We only ask for
   avoidance and many blocked additions, not maximality in that family.
   A complete branch contributes zero, so no additive term remains. -/
namespace BlockTail
open DeltaFamily RankJoin OverlapRepair OverlapTree OverlapSelect
variable {V : Type} {H R : Family V} {F M : List (SetOf V)}
  {W D : List V} {a b K k w t : Nat}

def many (R : Family V) (X : SetOf V) (h : Nat) :=
  ∃ L : List V, L.Nodup ∧ h < L.length ∧ ∀ v ∈ L, ¬avoids R (put X v)

theorem exhausted {X : SetOf V} (u : width R (pts W) X 0)
    (ok : avoids R X) (n : W.length ≤ w) (h : many R X w) : False := by
  obtain ⟨L,nd,p,z⟩ := h
  suffices L.length ≤ W.length by omega
  apply EditPacking.size nd
  intro v hv
  apply Classical.byContradiction
  intro no
  apply z v hv
  intro E e s
  have l : live (pts W) X E := fun x hx wx =>
    (s x hx).resolve_right (fun eq => no (eq ▸ wx))
  obtain ⟨B,r,j⟩ := u E e l
  have g : ¬ E v := fun a => by have := List.length_pos_of_mem (j v a no); omega
  exact ok E e fun x hx => (s x hx).resolve_right (fun eq => g (eq ▸ hx))

theorem step (loc : locality H a b K) (all : ∀ v, v ∈ D)
    (indep : ∀ E, R E → avoids H E)
    (g : fixed M W) (targets : ∀ X ∈ M, avoids R X)
    (n : ∀ X ∈ M, width R (pts W) X k) (ka : k ≤ a)
    (c : closed H F W) (nd : M.Nodup) (m : M ⊆ F) (s : W.length ≤ w)
    (heavy : ∀ X ∈ M, many R X (w + depth t a b k w)) :
    (K+1)^t * M.length ≤ K^t * F.length := by
  induction k generalizing w W F M with
  | zero =>
    cases M with
    | nil => simp
    | cons X L =>
      have h : X ∈ X::L := by simp
      exact (exhausted (n X h) (targets X h) s (by simpa [depth] using heavy X h)).elim
  | succ k ih =>
    rcases trials loc all (fun _ _ E e _ => indep E e) g targets n ka c nd m t with
      ⟨_,r,u⟩|⟨Z,h,l⟩
    · exact Nat.le_trans (Nat.mul_le_mul_left _ u) (decay r)
    let z := (w+t*a)*b
    have hz : Z.length ≤ z :=
      Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.add_le_add_right s _))
    let budget := fun (_ i j : Nat) => (K+1)^t * j ≤ K^t * i
    have combine : ∀ {d n m u v}, budget d n m → budget d u v →
        budget (d+1) (n+u) (m+v) := by
      intro d n m u v x y
      unfold budget at *
      rw [Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add x y
    apply mergeBits (prop:=budget) (d:=0) @combine c nd m g Z
    intro G N p j u v f
    refine ih (w:=w+z) f (fun X hx => targets X (v hx)) (fun X hx => l X (v hx))
      (by omega) p j u (by rw [List.length_append]; omega) ?_
    intro X hx
    have q := heavy X (v hx)
    change many R X (w + (depth t a b k (w+z) + z)) at q
    rwa [Nat.add_assoc, Nat.add_comm z]

theorem bound (loc : locality H a b K) (all : ∀ v, v ∈ D)
    (indep : ∀ E, R E → avoids H E)
    (targets : ∀ X ∈ M, avoids R X)
    (ranked : ∀ E, R E → ∃ L : List V, L.length ≤ a ∧ sub E (pts L))
    (c : closed H F []) (nd : M.Nodup) (m : M ⊆ F)
    (heavy : ∀ X ∈ M, many R X (depth t a b a 0)) :
    (K+1)^t * M.length ≤ K^t * F.length := by
  apply step loc all indep (by simp [fixed,agree]) targets _ (Nat.le_refl a)
    c nd m (Nat.le_refl _) (by simpa using heavy)
  intro X _ E h _
  obtain ⟨L,n,s⟩ := ranked E h
  exact ⟨L,n,fun v hv _ => s v hv⟩

end BlockTail
