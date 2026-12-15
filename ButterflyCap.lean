import ButterflyBlock
import SilentCones
import TriangleCap

/- The row universe depends only on the candidate edge set H. -/
namespace ButterflyCap
open SilentCore Cone BlockTools ButterflyBlock
open ButterflyCone (Oriented base)
variable {V : Type} {H A B : Dig V} {S : V → Prop} {k K : Nat}

def wire (H A : Dig V) (S : V → Prop) : Mat (Option (Mark H)) V
  | none, x => S x
  | some e, x => e.val.1 = x ∨ (e.val.2 = x ∧ A e.val.1 e.val.2)

def marks (H : Dig V) : Mat (Option (Mark H)) V
  | none, _ => False
  | some e, x => e.val.2 = x

def outer (H : Dig V) (K : Nat) := glue (marks H) K (wire H (fun _ _ => False) (fun _ => False))
abbrev Rows (H : Dig V) (K : Nat) := Row (outer H K)
abbrev Cols (H : Dig V) (K : Nat) := Col (outer H K) K
abbrev hub (H : Dig V) (K : Nat) : Rows H K := .inl (.inl none)
abbrev port (H : Dig V) (K : Nat) (x : V) : Cols H K := .inl (.inl x)
abbrev row (K : Nat) (e : Mark H) : Rows H K := .inl (.inl (some e))
def net (H : Dig V) (K : Nat) (A : Dig V) (S : V → Prop) :=
  glue (outer H K) K (glue (marks H) K (wire H A S))
abbrev host (H : Dig V) (K : Nat) (A : Dig V) := net H K A (fun _ => True)

theorem distinct (o : Oriented H) (e : Mark H) : e.val.1 ≠ e.val.2 := by
  rcases e with ⟨⟨a,b⟩,m⟩
  change a ≠ b
  change H a b at m
  rintro rfl
  exact o _ _ m m

theorem pair {x y : V} (n : x ≠ y) {e : Mark H}
    (p : wire H A S (some e) x) (q : wire H A S (some e) y) :
    (e.val = (x,y) ∧ A x y) ∨ (e.val = (y,x) ∧ A y x) := by
  rcases e with ⟨⟨a,b⟩,_⟩
  simp [wire] at *
  grind

theorem unique (o : Oriented H) {x y : V} (n : x ≠ y) {e d : Mark H}
    (p : wire H A S (some e) x) (q : wire H A S (some e) y)
    (u : wire H A S (some d) x) (v : wire H A S (some d) y) : e = d := by
  apply Subtype.ext
  have a := pair n p q
  have b := pair n u v
  have h := e.property
  have g := d.property
  have no := o x y
  grind

open scoped Classical
theorem onlyHub (o : Oriented H) {e : Mark H} {x : V} (m : wire H A S (some e) x)
    {z : Option (Mark H) × V} (p : fly (wire H A S) (some e) x z) :
    z = (none,if e.val.1 = x then e.val.2 else e.val.1) := by
  rcases z with ⟨r,y⟩
  obtain ⟨ne,n,p,q,t⟩ := p
  have u := pair n m p
  cases r with
  | none =>
    have d := distinct o e
    simp only [Prod.mk.injEq,true_and]
    split <;> grind
  | some f => exact (ne (congrArg some (unique o n m p q t))).elim

theorem noWire (o : Oriented H) (gt : 1 < k) {D : Mat (Option (Mark H)) V}
    (h : Feasible (wire H A S) D k) : ∀ r c, ¬ D r c := by
  classical
  have no : ∀ e x, ¬ D (some e) x := by
    intro e x m
    exact Nat.not_le.mpr gt (single _ (h.2 _ _ m)
      (fun _ f => onlyHub o (h.1 _ _ m) (flySub h.1 f)))
  rintro (_|e) x m
  · have b := empty (h.2 _ _ m) (by
      rintro ⟨_|e,y⟩ f
      · exact f.1 rfl
      · exact no _ _ f.2.2.2.1)
    omega
  · exact no _ _ m

theorem upper (o : Oriented H) (pos : 1 ≤ K) {r : Rows H K} {c : Cols H K}
    (m : atLevel (host H K A) k r c) : k ≤ K := by
  obtain ⟨D,h,p⟩ := m
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨mid,old⟩ := strip gt h
  obtain ⟨_,_,_,_,d⟩ := old _ _ p
  obtain ⟨low,plain⟩ := strip gt mid
  obtain ⟨_,_,_,_,e⟩ := plain _ _ d
  exact noWire o (Nat.lt_of_le_of_lt pos gt) low _ _ e

theorem liftSpoke (o : Oriented H) (inc : ∀ x y, A x y → H x y) {x : V}
    (m : Many k (fun y => S y ∧ base A x y)) :
    Many k (fly (wire H A S) none x) := by
  apply mapMany (fun y z => z.2 = y) _ _ m
  · rintro y ⟨s,a|a⟩
    · let e : Mark H := ⟨(x,y),inc _ _ a⟩
      exact ⟨(some e,y),⟨by simp,distinct o e,s,Or.inl rfl,Or.inr ⟨rfl,a⟩⟩,rfl⟩
    · let e : Mark H := ⟨(y,x),inc _ _ a⟩
      exact ⟨(some e,y),⟨by simp,Ne.symm (distinct o e),s,Or.inr ⟨rfl,a⟩,Or.inl rfl⟩,rfl⟩
  · exact fun _ _ _ a b => a.symm.trans b

theorem liftCore (o : Oriented H) (inc : ∀ x y, A x y → H x y)
    (le : k ≤ K) (ok : ∀ x, S x → peel (base A) k S x) :
    Feasible (host H K A) (net H K A S) k := by
  constructor
  · apply sub; apply sub
    rintro (_|e) x <;> simp [wire]
  apply extend le
  · apply sub
    rintro (_|e) x <;> simp [wire]; exact Or.inl
  rintro (r|e) (x|⟨d,i⟩) m
  · cases r with
    | none =>
      right
      exact push (fun z => (.inl z.1,.inl z.2)) (by simp [Prod.ext_iff])
        (fun _ w => ⟨fun h => w.1 (Sum.inl.inj h),fun h => w.2.1 (Sum.inl.inj h),
          w.2.2⟩) (liftSpoke o inc (ok _ m).2)
    | some f =>
      rcases (show wire H A S (some f) x from m) with p|p
      · exact .inl (.inl p)
      · exact .inr (weaken le (marked (P:=marks H) (r:=some f) (c:=x) p.1))
  all_goals exact Or.inl m

theorem neighbor (c : Cols H K) :
    net H K A S (hub H K) c → ∃ x, c = port H K x ∧ S x := by
  rcases c with (x|⟨e,i⟩)|⟨d,j⟩
  · exact fun m => ⟨x,rfl,m⟩
  · rcases e with ⟨⟨_|f,y⟩,p⟩
    · exact False.elim p
    · simp [net,hub,glue]
  · rcases d with ⟨⟨r,t⟩,p⟩
    intro h
    change Sum.inl none = r at h
    subst r
    rcases t with y|⟨e,i⟩
    · exact False.elim p
    rcases e with ⟨⟨_|f,y⟩,q⟩
    · exact False.elim q
    · simp [outer,glue] at p

theorem twoCols {x y : V} (n : x ≠ y) {r : Rows H K} (ne : hub H K ≠ r)
    (p : net H K A S r (port H K x)) (q : net H K A S r (port H K y)) :
    ∃ e : Mark H, r = row K e ∧ wire H A S (some e) x ∧ wire H A S (some e) y := by
  rcases r with (_|e)|d
  · rename_i a
    cases a with
    | none => exact (ne rfl).elim
    | some e => exact ⟨e,rfl,p,q⟩
  · change x = e.val.2 at p
    change y = e.val.2 at q
    exact (n (p.trans q.symm)).elim
  · change Sum.inl x = d.val.2 at p
    change Sum.inl y = d.val.2 at q
    exact (n (Sum.inl.inj (p.trans q.symm))).elim

theorem project (o : Oriented H) {D : Mat (Rows H K) (Cols H K)}
    (h : Feasible (host H K A) D k) (r : Rows H K) (c : Cols H K) (p : D r c) :
    net H K A (coreAt (base A) k) r c := by
  let U := fun x => D (hub H K) (port H K x)
  have valid : ∀ x, U x → peel (base A) k U x := by
    intro x m
    let R := fun z : Rows H K × Cols H K => fun y =>
      x ≠ y ∧ ∃ e : Mark H, z = (row K e,port H K y) ∧
        wire H A (fun _ => True) (some e) x ∧ wire H A (fun _ => True) (some e) y
    refine ⟨m,mapMany R ?_ ?_ (h.2 _ _ m)⟩
    · rintro ⟨s,d⟩ ⟨ne,n,u,v,w⟩
      obtain ⟨y,rfl,_⟩ := neighbor d (h.1 _ _ u)
      have diff : x ≠ y := fun e => n (congrArg (port H K) e)
      obtain ⟨e,rfl,l,t⟩ := twoCols diff ne (h.1 _ _ v) (h.1 _ _ w)
      exact ⟨y,⟨u,(pair diff l t).imp And.right And.right⟩,diff,e,rfl,l,t⟩
    · rintro _ _ y ⟨n,e,rfl,a,b⟩ ⟨_,d,rfl,s,t⟩
      rw [unique o n a b s t]
  have a := h.1 _ _ p
  rcases r with ((_ | e)|_)|_ <;> rcases c with (x|_)|_ <;> try exact a
  exact ⟨U,p,valid⟩

theorem labels (o : Oriented H) (inc : ∀ x y, A x y → H x y) (pos : 1 ≤ K)
    (k : Nat) (r : Rows H K) (c : Cols H K) :
    atLevel (host H K A) k r c ↔ k ≤ K ∧ net H K A (coreAt (base A) k) r c := by
  constructor
  · intro m
    have le := upper o pos m
    obtain ⟨_,h,p⟩ := m
    exact ⟨le,project o h r c p⟩
  · rintro ⟨le,m⟩
    exact ⟨_,liftCore o inc le (TriangleCap.greatest _ _),m⟩

theorem edit (o : Oriented H) (A B : Dig V) (K : Nat) (r : Rows H K) (c : Cols H K) :
    (¬ (host H K A r c ↔ host H K B r c)) ↔
    ∃ e : Mark H, r = row K e ∧ c = port H K e.val.2 ∧ ¬ (A e.val.1 e.val.2 ↔ B e.val.1 e.val.2) := by
  constructor
  · intro m
    rcases r with ((_ | e)|d)|f <;> rcases c with (x|⟨a,i⟩)|⟨b,j⟩ <;>
      simp [host,net,glue,wire] at m
    have eq : x = e.val.2 := by grind
    exact ⟨e,rfl,congrArg (port H K) eq,by grind⟩
  · rintro ⟨e,rfl,rfl,m⟩
    simpa [host,net,glue,wire,port,row,distinct o e] using m

theorem common {r : Rows H K} {c : Cols H K} {T : V → Prop}
    (l : host H K A r c) (p : host H K B r c) (eq : ∀ x, S x ↔ T x) :
    net H K A S r c ↔ net H K B T r c := by
  have e : S = T := funext fun x => propext (eq x)
  subst T
  rcases r with ((_ | e)|_)|_ <;> rcases c with (x|_)|_ <;> first
    | exact Iff.rfl
    | exact ⟨fun _ => p,fun _ => l⟩

open SilentCones (left oriented undirected)
theorem frozen {H : Dig (Vertex V)} (o : Oriented H)
    (iA : ∀ x y, left A x y → H x y) (iB : ∀ x y, left B x y → H x y)
    (u : ∀ x, Two (graph A) x) (v : ∀ x, Two (graph B) x)
    (r : Rows H 3) (c : Cols H 3) (p : host H 3 (left A) r c) (q : host H 3 (left B) r c)
    (k : Nat) :
    atLevel (host H 3 (left A)) k r c ↔ atLevel (host H 3 (left B)) k r c := by
  rw [labels o iA (by decide),labels o iB (by decide),undirected,undirected]
  exact and_congr_right fun _ => common p q
    (fun x => (TriangleCap.twoLevels u k x).trans (TriangleCap.twoLevels v k x).symm)

theorem backQuery {s t : V} {r : V → Nat} {N : Nat} {H : Dig (Vertex V)}
    (o : Oriented H) (ord : Ordered A r) (bound : ∀ j, r j < N)
    (a : Thin A) (b : Thin (rev A)) (sink : ∀ j, ¬A t j) (src : ∀ j, ¬A j s)
    (inc : ∀ x y, left (back A s t) x y → H x y) :
    (atLevel (host H 3 (left (back A s t))) 3 (hub H 3) (port H 3 (false,s,0))
      ↔ Path A s t) ∧
    (¬Path A s t → ∀ x y, host H 3 (left A) x y → host H 3 (left (back A s t)) x y →
      ∀ k, atLevel (host H 3 (left A)) k x y ↔
        atLevel (host H 3 (left (back A s t))) k x y) := by
  obtain ⟨init,test,no⟩ := SilentCore.query ord bound a b sink src
  constructor
  · rw [labels o inc (by decide),undirected]
    change (3 ≤ 3 ∧ coreAt _ 3 _) ↔ _
    rw [coreThree,test]
    simp
  · have pre : ∀ x y, left A x y → H x y :=
      fun x y m => inc _ _ ⟨m.1,(oneEdge x y).mpr (.inl m.2)⟩
    exact fun n => frozen o pre inc init (no n)

end ButterflyCap
