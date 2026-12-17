import FiberCount

/- The forbidden sets in H are local to the domain being enumerated.
   Forcing an independent set preserves every bit outside distance two. -/
namespace OverlapRepair
open DeltaFamily NetDelta EditPacking
variable {V : Type} {H : Family V} {A X W : SetOf V} {D B : List V}

def avoids (H : Family V) (S : SetOf V) := ∀ e, H e → ¬sub e S
def ring (H : Family V) (A : SetOf V) (x : V) :=
  A x ∨ ∃ e, H e ∧ e x ∧ ∃ y, e y ∧ A y

theorem downward (H : Family V) : hereditary (avoids H) :=
  fun _ _ s h e g t => h e g (comp t s)

theorem repair (all : ∀ v, v ∈ D) (m : maximal (avoids H) X) (f : avoids H A) :
    ∃ Y, maximal (avoids H) Y ∧ sub A Y ∧
      ∀ v, ¬ring H (ring H A) v → (X v ↔ Y v) := by
  let U : SetOf V := fun v => A v ∨ (X v ∧ ¬ring H A v)
  have u : avoids H U := by
    intro e h s
    by_cases meet : ∃ v, e v ∧ A v
    · exact f e h (fun v hv => (s v hv).resolve_right
        (fun t => t.2 (.inr ⟨e,h,hv,meet⟩)))
    exact m.1 e h fun v hv => ((s v hv).resolve_left (fun a => meet ⟨v,hv,a⟩)).1
  obtain ⟨t,k⟩ := NetDelta.complete (downward H) all u
  refine ⟨_,t,fun _ a => k _ (.inl a),?_⟩
  intro v far
  refine ⟨fun a => k v (.inr ⟨a,fun b => far (.inl b)⟩),fun a => ?_⟩
  have g : avoids H (put X v) := by
    intro e h s
    by_cases hit : e v
    · apply t.1 e h
      intro z hz
      rcases s z hz with l|rfl
      · exact k z (.inr ⟨l,fun b => far (.inr ⟨e,h,hit,z,hz,b⟩)⟩)
      exact a
    exact m.1 e h fun z hz => (s z hz).resolve_right (fun q => hit (q ▸ hz))
  exact m.2 _ g (fun _ z => .inl z) v (.inr rfl)

open Classical
noncomputable section

def variants (B : List V) (Y : SetOf V) : List (SetOf V) :=
  (FiberCount.rows [false,true] (fun _ => false) B).map
    fun g v => if v ∈ B then g v = true else Y v

theorem capacity (B : List V) (Y : SetOf V) :
    (variants B Y).length = 2 ^ B.length := by
  rw [variants,List.length_map,FiberCount.count]
  rfl

theorem reconstruct {Y : SetOf V} (e : ∀ v, v ∉ B → (X v ↔ Y v)) :
    X ∈ variants B Y := by
  obtain ⟨g,h,u⟩ := FiberCount.represent [false,true]
    (by intro z; cases z <;> simp) (fun _ => false) (fun v => decide (X v)) B
  refine List.mem_map.mpr ⟨g,h,funext fun v => propext ?_⟩
  by_cases a : v ∈ B
  · simp [a,u v a]
  simpa [a] using (e v a).symm

/-- Each success has at most 2^|B| preimages, counting by a list cover.
    F may already condition on arbitrary observations away from B. -/
theorem force (F : List (SetOf V)) (nd : F.Nodup)
    (localize : ∀ X ∈ F, ∃ Y ∈ F, sub A Y ∧ ∀ v, v ∉ B → (X v ↔ Y v)) :
    F.length ≤ (pick F (sub A)).length * 2^B.length := by
  refine Nat.le_trans (EditPacking.size (R:=(pick F (sub A)).flatMap (variants B)) nd ?_)
    (upper _ (fun y _ => Nat.le_of_eq (capacity B y)))
  intro X h
  obtain ⟨Y,t,s,e⟩ := localize X h
  exact List.mem_flatMap.mpr ⟨Y,picked.mpr ⟨t,s⟩,reconstruct e⟩

theorem avoidsBound (F : List (SetOf V)) (nd : F.Nodup)
    (localize : ∀ X ∈ F, ∃ Y ∈ F, sub A Y ∧ ∀ v, v ∉ B → (X v ↔ Y v))
    {K : Nat} (cap : 2^B.length ≤ K+1) :
    (K+1) * (pick F (fun X => ¬sub A X)).length ≤ K * F.length := by
  have a := Nat.le_trans (force F nd localize)
    (Nat.mul_le_mul_left (pick F (sub A)).length cap)
  rw [Nat.mul_comm _ (K+1),Nat.succ_mul] at a
  have e := EditPacking.split F (sub A)
  have t := congrArg (fun j => K * j) e
  simp only [Nat.mul_add] at t
  rw [Nat.succ_mul]
  omega

inductive reductions (K : Nat) : Nat → Nat → Nat → Prop
  | start (n) : reductions K 0 n n
  | step {t n m l} : reductions K t n m → (K+1)*l ≤ K*m → reductions K (t+1) n l

theorem decay {t K n m : Nat} (h : reductions K t n m) :
    (K+1)^t * m ≤ K^t * n := by
  induction h with
  | start => simp
  | @step t n m l _ b ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ih
end
end OverlapRepair
