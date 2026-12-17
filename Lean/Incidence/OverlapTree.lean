import OverlapRepair

/- Rank decreases when a newly inspected set hits every live residual edge.
   Keep full edges so that branches with different fixed bits share a model. -/
namespace OverlapTree
open DeltaFamily OverlapRepair
variable {V : Type} {R : Family V} {W Z X E : SetOf V} {k : Nat}

def live (W X E : SetOf V) := ∀ v, E v → W v → X v

def width (R : Family V) (W X : SetOf V) (k : Nat) :=
  ∀ E, R E → live W X E →
    ∃ D : List V, D.length ≤ k ∧ ∀ v, E v → ¬W v → v ∈ D

theorem decrease (a : width R W X (k+1))
    (hit : ∀ E, R E → live W X E → ∃ v, E v ∧ ¬W v ∧ Z v) :
    width R (union W Z) X k := by
  classical
  intro F e h
  have t : live W X F := fun v b w => h v b (.inl w)
  obtain ⟨D,n,s⟩ := a F e t
  obtain ⟨x,u,v,z⟩ := hit F e t
  refine ⟨D.erase x,?_,?_⟩
  · rw [List.length_erase_of_mem (s x u v)]
    omega
  exact fun y b m => (List.mem_erase_of_ne (show y ≠ x from fun j =>
    m (.inr (j.symm ▸ z)))).mpr (s y b (fun f => m (.inl f)))

theorem outside (a : width R W X 0) (m : maximal (avoids R) X)
    {v : V} (n : ¬W v) : X v := by
  have p : avoids R (put X v) := by
    intro F e t
    have l : live W X F :=
      fun z b w => (t z b).resolve_right (fun eq => n (eq ▸ w))
    obtain ⟨D,k,h⟩ := a F e l
    have d : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    have f : ¬F v := fun b => by have := h v b n; simp [d] at this
    exact m.1 F e fun z b => (t z b).resolve_right (fun eq => f (eq ▸ b))
  exact m.2 _ p (fun _ t => .inl t) v (.inr rfl)

theorem leaf (a : width R W X 0) (p : maximal (avoids R) X)
    (b : width R W Z 0) (q : maximal (avoids R) Z)
    (same : ∀ v, W v → (X v ↔ Z v)) : X = Z := by
  apply funext
  intro v
  apply propext
  by_cases w : W v
  · exact same v w
  exact ⟨fun _ => outside b q w,fun _ => outside a p w⟩

/-- A binary test reads one bit. An early leaf filters t separated edges.
    Such leaves carry no additive charge. -/
inductive tree (K t : Nat) : Nat → Nat → Nat → Prop
  | thin {n m d f} : reductions K t n f → m ≤ f → tree K t d n m
  | one {n m d} : m ≤ 1 → tree K t d n m
  | fork {n m d u v} : tree K t d n m → tree K t d u v →
      tree K t (d+1) (n+u) (m+v)

theorem aggregate {K t d n m : Nat} (a : tree K t d n m) :
    (K+1)^t * m ≤ K^t * n + (K+1)^t * 2^d := by
  induction a with
  | thin h b =>
    exact Nat.le_trans (Nat.mul_le_mul_left _ b)
      (Nat.le_trans (decay h) (Nat.le_add_right _ _))
  | one b =>
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans b
      (Nat.pow_pos (by decide : 0 < 2)))) (Nat.le_add_left _ _)
  | @fork n m d u v _ _ x y =>
    rw [Nat.mul_add,Nat.mul_add,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    omega
end OverlapTree
