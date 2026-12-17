import Keyed

/- The same scalar level is applied to every demand. A minimum can
   decrease after deletion, hence the running maximum in the label. -/
namespace IntervalPeel
open DeltaFamily
variable {A I K W : Type} (G : Keyed.Graph A I K W) {S T : SetOf A} {x : A}

def uniform (k : Nat) := {G with need := fun _ _ => k}

def bounds (S : SetOf A) (floor : Nat) :=
  sub S G.obj ∧ sub S (Keyed.live (uniform G floor)) ∧
  ∀ k, floor < k → sub (Keyed.live (uniform G k)) S

def pick (S : SetOf A) (x : A) (m : Nat) :=
  S x ∧ sub S (Keyed.step (uniform G m) S) ∧
  ∀ k, m < k → ¬ Keyed.step (uniform G k) S x

theorem start : bounds G G.obj 0 := by
  refine ⟨reflSub _,fun x e => ⟨G.obj,?_,e⟩,fun _ _ x h => (Keyed.greatest _ h).1⟩
  intro y g
  exact ⟨g,fun _ _ => ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩

theorem supported {f m : Nat} (b : bounds G S f) (p : pick G S x m) :
    sub S (Keyed.live (uniform G (max f m))) := by
  rcases Nat.le_total m f with e|e
  · rw [Nat.max_eq_left e]; exact b.2.1
  rw [Nat.max_eq_right e]
  exact fun _ h => ⟨S,p.2.1,h⟩

theorem excluded {f m k : Nat} (b : bounds G S f) (p : pick G S x m)
    (u : max f m < k) : ¬Keyed.live (uniform G k) x := by
  intro y
  exact p.2.2 k (by omega) (Keyed.mono _ (b.2.2 k (by omega)) x (Keyed.greatest _ y))

theorem label {f m : Nat} (b : bounds G S f) (p : pick G S x m) :
    Keyed.live (uniform G (max f m)) x ∧
    ∀ k, Keyed.live (uniform G k) x → k ≤ max f m :=
  ⟨supported G b p _ p.1,fun _ e => Nat.le_of_not_gt (fun h => excluded G b p h e)⟩

theorem advance {f m : Nat} (b : bounds G S f) (p : pick G S x m) :
    bounds G (fun y => S y ∧ y ≠ x) (max f m) :=
  ⟨fun _ a => b.1 _ a.1,fun _ a => supported G b p _ a.1,
    fun k h y e => ⟨b.2.2 k (by omega) _ e,fun eq => excluded G b p h (eq ▸ e)⟩⟩

/- A key may have many witnesses. The range decrement occurs
   precisely once, when the last covering witness disappears. -/
def cover (atPos : Nat → W → Prop) (S : SetOf A) (i : Nat) :=
  ∃ w, atPos i w ∧ sub (G.dep w) S

theorem cell {r : Nat → W → Prop} {i j : Nat} (same : ∀ w, r i w ↔ r j w) :
    cover G r S i ↔ cover G r S j :=
  ⟨fun ⟨w,a,b⟩ => ⟨w,(same w).mp a,b⟩,fun ⟨w,a,b⟩ => ⟨w,(same w).mpr a,b⟩⟩

theorem constant {l h i j : Nat} (lo : i ≤ j)
    (a : ¬(i < l ∧ l ≤ j)) (b : ¬(i < h ∧ h ≤ j)) :
    (l ≤ i ∧ i < h) ↔ (l ≤ j ∧ j < h) := by omega

theorem once {r : Nat → W → Prop} {i : Nat}
    (s : sub T S) (dead : ¬cover G r S i) : ¬cover G r T i :=
  fun ⟨w,e,t⟩ => dead ⟨w,e,comp t s⟩

theorem wedge {s t u d : Nat} (a : s ≤ t) :
    (t ≤ s+d ∧ t-d ≤ u ∧ u ≤ s+d) ↔
    t ≤ s+d ∧ (s ≤ u+d ∧ u ≤ s+d) ∧ (t ≤ u+d ∧ u ≤ t+d) := by omega

end IntervalPeel
