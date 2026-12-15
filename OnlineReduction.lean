import HostSize
import Rollback

namespace Online
open SilentCore
variable {d : Nat} {M : Matrix d} {u v : Vec d}

inductive Kind | core | triangle | butterfly
def test (M : Matrix d) (D : Dig (Site d)) : Kind → Prop
  | .core => coreYes D
  | .triangle => triangleYes M D
  | .butterfly => butterflyYes M D

def same (M : Matrix d) (A B : Dig (Site d)) : Kind → Prop
  | .core => ∀ x k, Cone.coreAt (graph A) k x ↔ Cone.coreAt (graph B) k x
  | .triangle => ∀ x y, triGraph M A x y → triGraph M B x y → ∀ k,
      Cone.edgeAt (triGraph M A) k x y ↔ Cone.edgeAt (triGraph M B) k x y
  | .butterfly => ∀ x y, biGraph M A x y → biGraph M B x y → ∀ k,
      ButterflyBlock.atLevel (biGraph M A) k x y ↔ ButterflyBlock.atLevel (biGraph M B) k x y

theorem Frozen.each {A B : Dig (Site d)} (h : Frozen M A B) (i : Kind) : same M A B i := by
  cases i
  · exact h.vertices
  · exact h.triangles
  · exact h.butterflies

theorem readSame (M : Matrix d) (A B : Dig (Site d)) (i : Kind)
    (h : same M A B i) : test M A i ↔ test M B i := by
  cases i with
  | core =>
    simpa only [Cone.coreThree] using h (sPort d) 3
  | triangle => exact h (TriangleCap.hub _ _) (TriangleCap.port _ _ (sPort d)) trivial trivial 3
  | butterfly => exact h (ButterflyCap.hub _ _) (ButterflyCap.port _ _ (sPort d)) trivial trivial 3

theorem readFinal (M : Matrix d) (u v : Vec d) (i : Kind) :
    test M (frame M u v (slots d+1)) i ↔ yes M u v := by
  obtain ⟨a,b,c⟩ := answers M u v
  cases i
  · exact a
  · exact b
  · exact c

theorem before (M : Matrix d) (u v : Vec d) (i : Kind) :
    ¬test M (frame M u v (slots d)) i := by
  have e := (prefixTwo M u v (slots d) (.inl (Nat.le_refl _)) (sPort d)).2
  cases i with
  | core => exact e
  | triangle =>
    unfold test triangleYes triGraph
    rw [TriangleCap.graphLabels _ (frameGraph M u v _)]
    exact fun p => e ((Cone.coreThree _ _).mp p.2)
  | butterfly =>
    unfold test butterflyYes biGraph
    rw [ButterflyCap.labels (SilentCones.oriented _) (frameLeft M u v _) (by decide),
      SilentCones.undirected]
    exact fun p => e ((Cone.coreThree _ _).mp p.2)

/-- The last insertion changes at least one old label precisely on positive inputs. -/
theorem flag (M : Matrix d) (u v : Vec d) (i : Kind) :
    (¬ same M (frame M u v (slots d)) (frame M u v (slots d+1)) i) ↔ yes M u v := by
  constructor
  · intro h
    exact Classical.byContradiction (fun n => h ((allFrozen M u v _ _ (.inr n)).each i))
  · intro p h
    exact before M u v i ((readSame M _ _ i h).mpr ((readFinal M u v i).mpr p))

def quiet (M : Matrix d) (u v : Vec d) (i : Kind) :=
  ∀ p, p ≤ slots d → same M (frame M u v p) (frame M u v (p+1)) i

theorem silence (M : Matrix d) (u v : Vec d) (i : Kind) : quiet M u v i ↔ ¬yes M u v := by
  constructor
  · exact fun h y => (flag M u v i).mpr y (h _ (Nat.le_refl _))
  · exact fun n p _ => (allFrozen M u v p (p+1) (.inr n)).each i

inductive Interface | membership | changed

def output (M : Matrix d) (u v : Vec d) (i : Kind) : Interface → Prop
  | .membership => test M (frame M u v (slots d+1)) i
  | .changed => ¬same M (frame M u v (slots d)) (frame M u v (slots d+1)) i

theorem decode (M : Matrix d) (u v : Vec d) (i : Kind) (mode : Interface) :
    output M u v i mode ↔ yes M u v := by
  cases mode
  · exact readFinal M u v i
  · exact flag M u v i

open scoped Classical
abbrev Input (d : Nat) := Vec d × Vec d
noncomputable def bit (M : Matrix d) (x : Input d) := decide (yes M x.1 x.2)

/- The hypothesis is about runs on this fixed update sequence from the
   preprocessed heap. Only quiet sequences are charged the asserted budget. -/
structure Solver {C : Type} (step : Rollback.Code C) (init : Input d → C)
    (heap : Rollback.Heap) (M : Matrix d) (i : Kind) (mode : Interface) (fuel : Nat) : Prop where
  runs : ∀ x, ∃ n b, Rollback.Halts step heap (init x) n b ∧
    (b = true ↔ output M x.1 x.2 i mode) ∧ (quiet M x.1 x.2 i → n ≤ fuel)

variable {C : Type} {step : Rollback.Code C} {init : Input d → C}
    {heap : Rollback.Heap} {i : Kind} {mode : Interface} {fuel : Nat}

theorem boundedRun (h : Solver step init heap M i mode fuel) (x : Input d) :
    ∃ n, Rollback.Halts step heap (init x) n (bit M x) ∧ (bit M x = false → n ≤ fuel) := by
  obtain ⟨n,b,t,correct,fast⟩ := h.runs x
  have eq : b = bit M x := by
    apply Bool.eq_iff_iff.mpr
    simp only [bit,decide_eq_true_eq,correct,decode]
  rw [← eq]
  exact ⟨n,t,fun z => fast ((silence _ _ _ _).mpr (fun y => by
    have := correct.mpr ((decode _ _ _ _ _).mpr y)
    simp [z] at this))⟩

/-- Any finite sequence of vector pairs, with independent rollback after each bit. -/
theorem transfer (h : Solver step init heap M i mode fuel) (xs : List (Input d)) :
    Rollback.stream step fuel heap (xs.map init) = (xs.map (bit M),heap) ∧
    ∀ x, (Rollback.run step fuel heap (init x) []).log.length ≤ fuel := by
  refine ⟨Rollback.online init (bit M) (boundedRun h) xs,fun x => ?_⟩
  obtain ⟨_,p,f⟩ := boundedRun h x
  exact (Rollback.cutoff p f).2
end Online
