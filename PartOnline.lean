import PartCore
import PartCone
import OnlineReduction

namespace PartOnline
open Part PartCore SilentCore Online
open PartCone (shade hub port host base)
variable {d : Nat} {M : Matrix d} {u v : Vec d}

theorem parts : ThreeParts Color := by
  intro i j
  cases i <;> cases j <;> first
    | exact ⟨.A,by decide⟩
    | exact ⟨.B,by decide⟩
    | exact ⟨.C,by decide⟩

theorem four : PartBlock.FourParts (Option Color) := by
  intro i j k
  have aux : ∀ i j k : Option Color,
      (i ≠ none ∧ j ≠ none ∧ k ≠ none) ∨
      (i ≠ some .A ∧ j ≠ some .A ∧ k ≠ some .A) ∨
      (i ≠ some .B ∧ j ≠ some .B ∧ k ≠ some .B) ∨
      (i ≠ some .C ∧ j ≠ some .C ∧ k ≠ some .C) := by
    rintro (_|(_|_|_)) (_|(_|_|_)) (_|(_|_|_)) <;> decide
  rcases aux i j k with h|h|h|h <;> exact ⟨_,h⟩

abbrev ground (M : Matrix d) := net (allOn M)
abbrev g (M : Matrix d) (u v : Vec d) (p : Nat) := net (frame M u v p)
abbrev f (M : Matrix d) (u v : Vec d) (p : Nat) := host col (ground M) (g M u v p)
abbrev mark (d : Nat) : Node (Site d) := (source d,.a)
def target : Option Color → Nat
  | none => 1
  | some c => high c

theorem targetPos : Positive target := by
  rintro (_|c)
  · exact Nat.zero_lt_succ _
  · exact pos _

theorem within (M : Matrix d) (u v : Vec d) (p : Nat) :
    ∀ x y, g M u v p x y → ground M x y := by
  intro x y h
  exact h.imp_right (fun z => z.imp (fun w => ⟨w.1,w.2.1,inside _ _ _ _ _ _ w.2.2⟩)
    (fun w => ⟨w.1,w.2.1,inside _ _ _ _ _ _ w.2.2⟩))

theorem noLoop (M : Matrix d) (u v : Vec d) (p : Nat) :
    ∀ i, ¬frame M u v p i i := by
  intro i a
  rcases inside M u v p _ _ a with h|⟨eq,r⟩
  · exact Nat.lt_irrefl _ (order _ _ h)
  · rw [eq] at r
    contradiction

theorem full (M : Matrix d) (u v : Vec d) (p : Nat)
    {t : Option Color → Nat} (pt : Positive t) (x y : PartCone.Point col (ground M)) :
    truss (shade col (ground M)) (f M u v p) t x y ↔
    PartBlock.fits t ∧ PartCone.net col (ground M) (g M u v p)
      (core col (g M u v p) (base t)) x y :=
  PartCone.labels parts four (PartCone.free parts (free (noLoop M u v p)))
    sym proper (within M u v p) pt x y

theorem off (M : Matrix d) (u v : Vec d) (p : Nat)
    (n : p ≤ slots d ∨ ¬yes M u v) : ∀ i, ¬Active (frame M u v p) i := by
  unfold frame
  split
  · exact acyclic order
  · rename_i late
    exact negative order bounded (fun h => n.resolve_left late (Online.query.mp h))

inductive Task | vertex | edge

def read (M : Matrix d) (u v : Vec d) (p : Nat) : Task → Prop
  | .vertex => core col (g M u v p) high (mark d)
  | .edge => truss (shade col (ground M)) (f M u v p) target
      (hub col (ground M)) (port col (ground M) (mark d))

theorem signal (M : Matrix d) (u v : Vec d) (p : Nat) (i : Task) :
    read M u v p i ↔ Active (frame M u v p) (source d) := by
  cases i
  · exact PartCore.query _ _
  · rw [read,full M u v p targetPos]
    have le : PartBlock.fits target := by rintro (_|(_|_|_)) <;> decide
    exact (and_iff_right le).trans (PartCore.query _ _)

theorem answer (M : Matrix d) (u v : Vec d) (i : Task) :
    read M u v (slots d+1) i ↔ yes M u v := by
  rw [signal,frame,if_neg (Nat.not_succ_le_self _)]
  exact ⟨fun h => Classical.byContradiction fun n =>
    negative order bounded (fun p => n (Online.query.mp p)) _ h,
    fun y => positive (Online.query.mpr y)⟩

def frozen (M : Matrix d) (u v : Vec d) (p q : Nat) : Task → Prop
  | .vertex => ∀ t, Positive t → ∀ x, core col (g M u v p) t x ↔ core col (g M u v q) t x
  | .edge => ∀ t, Positive t → ∀ x y, f M u v p x y → f M u v q x y →
      (truss (shade col (ground M)) (f M u v p) t x y ↔
       truss (shade col (ground M)) (f M u v q) t x y)

theorem silent (M : Matrix d) (u v : Vec d) (p q : Nat)
    (n : (p ≤ slots d ∧ q ≤ slots d) ∨ ¬yes M u v) (i : Task) :
    frozen M u v p q i := by
  have l := off M u v p (n.imp_left And.left)
  have r := off M u v q (n.imp_left And.right)
  have eq : ∀ t, Positive t → ∀ x, core col (g M u v p) t x ↔ core col (g M u v q) t x :=
    fun _ pt x => (PartCore.quiet l pt x).trans (PartCore.quiet r pt x).symm
  cases i
  · exact eq
  · intro t pt x y a b
    rw [full _ _ _ _ pt,full _ _ _ _ pt]
    exact and_congr_right fun _ => PartCone.common a b (eq (base t) (fun _ => pt _))

theorem flag (M : Matrix d) (u v : Vec d) (i : Task) :
    ¬frozen M u v (slots d) (slots d+1) i ↔ yes M u v := by
  constructor
  · exact fun h => Classical.byContradiction fun n => h (silent _ _ _ _ _ (.inr n) i)
  intro y same
  have last := (answer M u v i).mpr y
  apply off M u v (slots d) (.inl (Nat.le_refl _)) (source d)
  apply (signal M u v (slots d) i).mp
  cases i
  · exact (same high pos _).mpr last
  · exact (same target targetPos (hub col (ground M)) (port col (ground M) (mark d))
      trivial trivial).mpr last

def quiet (M : Matrix d) (u v : Vec d) (i : Task) :=
  ∀ p, p ≤ slots d → frozen M u v p (p+1) i

theorem silence (M : Matrix d) (u v : Vec d) (i : Task) :
    quiet M u v i ↔ ¬yes M u v := by
  exact ⟨fun h y => (flag _ _ _ _).mpr y (h _ (Nat.le_refl _)),
    fun n _ _ => silent _ _ _ _ _ (.inr n) i⟩

theorem diagonal (M : Matrix d) (u v : Vec d) (p : Nat) (k : Nat) (a : 0 < k)
    (x : Node (Site d)) : core col (g M u v p) (fun _ => k) x ↔ k = 1 := by
  constructor
  · intro h
    rcases limits (fun _ => a) h with e|e
    · exact congrFun e Color.A
    · have h1 : k = 1 := congrFun e Color.A
      have h2 : k = 2 := congrFun e Color.C
      omega
  · rintro rfl
    exact allLow _ _

theorem diagEdges (M : Matrix d) (u v : Vec d) (p q : Nat) (k : Nat) (a : 0 < k)
    (x y : PartCone.Point col (ground M)) (l : f M u v p x y) (r : f M u v q x y) :
    truss (shade col (ground M)) (f M u v p) (fun _ => k) x y ↔
    truss (shade col (ground M)) (f M u v q) (fun _ => k) x y := by
  rw [full M u v p (fun _ => a),full M u v q (fun _ => a)]
  exact and_congr_right fun _ => PartCone.common l r (fun z =>
    (diagonal _ _ _ _ _ a z).trans (diagonal _ _ _ _ _ a z).symm)

def adds {X : Type} (A B : Dig X) (x y : X) :=
  ¬A x y ∧ ∀ i j, B i j ↔ A i j ∨ (i = x ∧ j = y) ∨ (j = x ∧ i = y)

theorem step (M : Matrix d) (u v : Vec d) (p : Nat) :
    (g M u v p = g M u v (p+1) ∧ f M u v p = f M u v (p+1)) ∨
    ∃ x y, adds (g M u v p) (g M u v (p+1)) x y ∧
      adds (f M u v p) (f M u v (p+1)) (port col (ground M) x) (port col (ground M) y) := by
  rcases singleStep M u v p with eq|⟨s,z,n,eq⟩
  · left; unfold f g; rw [eq]; exact ⟨rfl,rfl⟩
  · let x : Node (Site d) := (z,.a)
    let y : Node (Site d) := (s,.b)
    have a : adds (g M u v p) (g M u v (p+1)) x y := by
      unfold g; rw [eq]
      exact ⟨by simp [x,y,net,fixed,n],PartCore.edit _ _ _⟩
    refine .inr ⟨x,y,a,a.1,?_⟩
    intro i j
    rcases i with ((_ | i)|_)|_ <;> rcases j with ((_ | j)|_)|_ <;>
      simp [port,f,host,PartCone.net,PartBlock.glue,TriangleCap.star,a.2]

def result (M : Matrix d) (u v : Vec d) (i : Task) : Interface → Prop
  | .membership => read M u v (slots d+1) i
  | .changed => ¬frozen M u v (slots d) (slots d+1) i

theorem decode (M : Matrix d) (u v : Vec d) (i : Task) (mode : Interface) :
    result M u v i mode ↔ yes M u v := by
  cases mode
  · exact answer M u v i
  · exact flag M u v i

variable {W : Type} {code : Rollback.Code W} {init : Input d → W}
  {heap : Rollback.Heap} {i : Task} {mode : Interface} {fuel : Nat}

theorem transfer (runs : ∀ x, ∃ n b, Rollback.Halts code heap (init x) n b ∧
    (b = true ↔ result M x.1 x.2 i mode) ∧ (quiet M x.1 x.2 i → n ≤ fuel))
    (xs : List (Input d)) :
    Rollback.stream code fuel heap (xs.map init) = (xs.map (bit M),heap) ∧
    ∀ x, (Rollback.run code fuel heap (init x) []).log.length ≤ fuel := by
  have bound : ∀ x, ∃ n, Rollback.Halts code heap (init x) n (bit M x) ∧
      (bit M x = false → n ≤ fuel) := by
    intro x
    obtain ⟨n,b,h,a,f⟩ := runs x
    have eq : b = bit M x := by
      apply Bool.eq_iff_iff.mpr
      simp only [bit,decide_eq_true_eq,a,decode]
    rw [← eq]
    exact ⟨n,h,fun z => f ((silence _ _ _ _).mpr (fun y => by
      have := a.mpr ((decode _ _ _ _ _).mpr y)
      simp [z] at this))⟩
  refine ⟨Rollback.online init (bit M) bound xs,fun x => ?_⟩
  obtain ⟨_,p,f⟩ := bound x
  exact (Rollback.cutoff p f).2
end PartOnline
