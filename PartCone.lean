import PartBlock
import TriangleCap

/- Transfer *all* positive profiles to support in one more part. -/
namespace PartCone
open SilentCore Part PartBlock BlockTools
open TriangleCap (star marks starSym)
open TriangleBlock (Sym Mark)
variable {V C : Type} {G H : Dig V} {col : V → C} {t : Option C → Nat} {S : V → Prop}

def color (col : V → C) (x : Option V) := x.map col
def base (t : Option C → Nat) (c : C) := t (some c)

abbrev Mid (H : Dig V) (C : Type) := Node (marks H) (Option C)
def outer (col : V → C) (H : Dig V) : Dig (Mid H C) :=
  glue (color col) (marks H) (fun _ _ => False)
abbrev Point (col : V → C) (H : Dig V) := Node (outer col H) (Option C)
def shade (col : V → C) (H : Dig V) : Point col H → Option C :=
  paint (paint (color col))
def net (col : V → C) (H G : Dig V) (S : V → Prop) : Dig (Point col H) :=
  glue (paint (color col)) (outer col H) (glue (color col) (marks H) (star G S))
abbrev host (col : V → C) (H G : Dig V) := net col H G (fun _ => True)
abbrev hub (col : V → C) (H : Dig V) : Point col H := .inl (.inl none)
abbrev port (col : V → C) (H : Dig V) (x : V) : Point col H := .inl (.inl (some x))

theorem proper (pr : Proper col G) : Proper (shade col H) (net col H G S) := by
  apply PartBlock.proper
  apply PartBlock.proper
  rintro (_|i) (_|j) h
  · exact h.elim
  · simp [color]
  · simp [color]
  · simpa [color] using pr _ _ (show G i j from h)

theorem marksProper (pr : Proper col H) : Proper (color col) (marks H) := by
  rintro (_|i) (_|j) h <;> try exact h.elim
  simpa [color] using pr _ _ (show H i j from h)

theorem outerOff (col : V → C) (H : Dig V) (x : Mid H C) :
    ¬outer col H (.inl none) x := by
  cases x
  · exact id
  · exact untouched (fun _ => id) (by rintro (_|_); all_goals exact id) _

theorem neighbor (z : Point col H) :
    host col H G (hub col H) z → ∃ x, z = port col H x := by
  rcases z with ((_ | i)|a)|b
  · exact False.elim
  · exact fun _ => ⟨_,rfl⟩
  · exact fun m => (untouched (P:=marks H) (G:=star G (fun _ => True)) (col:=color col)
      (fun _ => id) (by rintro (_|_); all_goals exact id) a m).elim
  · have s : Sym (outer col H) := PartBlock.sym (fun _ _ h => h.elim)
    exact fun m => (untouched (col:=paint (color col)) (G:=glue (color col) (marks H)
      (star G (fun _ => True))) (outerOff col H)
      (fun y e => outerOff col H y (s _ _ e)) b m).elim

theorem lift (s : Sym G) (pr : Proper col H) (inc : ∀ x y, G x y → H x y)
    (le : fits t) (h : Good col G (base t) S) :
    OK (shade col H) (host col H G) (net col H G S) t := by
  have subG : ∀ x y, net col H G S x y → host col H G x y := by
    apply sub
    apply sub
    rintro (_|_) (_|_) <;> simp [star]
  refine ⟨sym (sym (starSym s)),subG,?_⟩
  suffices a : OK (shade col H) (net col H G S) (net col H G S) t from a.2.2
  apply extend (sym (starSym s)) (sub (fun _ _ p => False.elim p)) le _
    (PartBlock.proper (fun _ _ p => False.elim p))
  rintro (x|x) (y|y) m c a b
  · right
    change star G S x y at m
    change color col x ≠ c at a
    change color col y ≠ c at b
    cases x <;> cases y
    · exact m.elim
    · rename_i y
      cases c with
      | none => exact (a rfl).elim
      | some d =>
        exact push (fun z => Sum.inl (some z)) (by simp)
          (fun z q => ⟨q.1,q.2.1,congrArg some q.2.2⟩)
          (h _ m d (fun e => b (congrArg some e)))
    · rename_i x
      cases c with
      | none => exact (b rfl).elim
      | some d =>
        exact push (fun z => Sum.inl (some z)) (by simp)
          (fun z q => ⟨q.2.1,q.1,congrArg some q.2.2⟩)
          (h _ m d (fun e => a (congrArg some e)))
    · rename_i x y
      exact weaken (le _) (marked (marksProper pr) (x:=some x) (y:=some y) (inc _ _ m) a b)
  all_goals exact .inl m

theorem project {D : Dig (Point col H)} (h : OK (shade col H) (host col H G) D t)
    (x y : Point col H) (m : D x y) :
    net col H G (core col G (base t)) x y := by
  let U := fun z => D (hub col H) (port col H z)
  have valid : Good col G (base t) U := by
    intro i hi c n
    have e := h.2.2 _ _ hi (some c) (by simp [shade,hub,paint,color])
      (by simpa [shade,port,paint,color] using n)
    apply Cone.mapMany (fun z j => z = port col H j) _ _ e
    · rintro z ⟨a,b,p⟩
      obtain ⟨j,rfl⟩ := neighbor _ (h.2.1 _ _ a)
      exact ⟨j,⟨a,h.2.1 _ _ b,Option.some.inj p⟩,rfl⟩
    · exact fun _ _ _ a b => a.trans b.symm
  have a := h.2.1 _ _ m
  rcases x with ((_ | x)|_)|_ <;> rcases y with ((_ | y)|_)|_ <;> try exact a
  · exact ⟨U,m,valid⟩
  · exact ⟨U,h.1 _ _ m,valid⟩

def bare (col : V → C) (G : Dig V) :=
  ∀ s, Positive s → ∀ x y, ¬truss col G s x y

theorem free (parts : ThreeParts C) (f : TriangleCap.Free G) : bare col G := by
  rintro s ps x y ⟨D,m,h⟩
  obtain ⟨c,a,b⟩ := parts (col x) (col y)
  obtain ⟨z,u,v,_⟩ := get (ps c) (h.2.2 _ _ m c a b)
  exact f _ _ _ (h.2.1 _ _ m) (h.2.1 _ _ u) (h.2.1 _ _ v)

theorem starBare (parts : ThreeParts C) (f : bare col G) :
    bare (color col) (star G S) := by
  rintro t pt x y ⟨D,m,h⟩
  let R := fun i j => D (some i) (some j)
  have q : OK col G R (base t) := by
    refine ⟨fun _ _ e => h.1 _ _ e,fun _ _ e => h.2.1 _ _ e,?_⟩
    intro i j e c a b
    apply Cone.mapMany (fun z l => z = some l) _ _ (h.2.2 _ _ e (some c)
      (fun u => a (Option.some.inj u)) (fun u => b (Option.some.inj u)))
    · rintro (_|l) ⟨w,v,d⟩
      · contradiction
      · exact ⟨l,⟨w,v,Option.some.inj d⟩,rfl⟩
    · exact fun _ _ _ a b => a.trans b.symm
  have no : ∀ i j, ¬D (some i) (some j) := fun i j e =>
    f (base t) (fun c => pt _) i j ⟨R,e,q⟩
  have n : ∀ i, ¬D (some i) none := by
    intro i p
    obtain ⟨c,a,_⟩ := parts (col i) (col i)
    obtain ⟨_|j,e,_,d⟩ := get (pt (some c)) (h.2.2 _ _ p (some c)
      (fun u => a (Option.some.inj u)) (by simp [color]))
    · contradiction
    · exact no i j e
  cases x <;> cases y
  · exact h.2.1 _ _ m
  · exact n _ (h.1 _ _ m)
  · exact n _ m
  · exact no _ _ m


theorem stripBare (parts : FourParts C) {u : C → Nat} (pt : Positive u) (hi : ¬fits u)
    (f : ∀ x y, ¬truss col G u x y) (P : Dig V) (x y : Node P C) :
    ¬truss (paint col) (glue col P G) u x y := by
  rintro ⟨D,m,h⟩
  obtain ⟨r,n⟩ := strip parts pt hi h
  rcases x with x|x <;> rcases y with y|y
  · exact f _ _ ⟨_,m,r⟩
  · exact n _ _ (h.1 _ _ m)
  all_goals exact n _ _ m

theorem labels (parts : ThreeParts C) (four : FourParts (Option C)) (f : bare col G)
    (s : Sym G) (pr : Proper col H) (inc : ∀ x y, G x y → H x y)
    (pt : Positive t) (x y : Point col H) :
    truss (shade col H) (host col H G) t x y ↔
      fits t ∧ net col H G (core col G (base t)) x y := by
  constructor
  · rintro ⟨D,m,h⟩
    refine ⟨?_,project h _ _ m⟩
    apply Classical.byContradiction
    intro hi
    exact stripBare four pt hi
      (stripBare four pt hi (starBare (S:=fun _ => True) parts f _ pt) (marks H))
      (outer col H) x y ⟨D,m,h⟩
  · rintro ⟨le,m⟩
    exact ⟨_,m,lift s pr inc le greatest⟩

theorem common {F : Dig V} {x y : Point col H} {T : V → Prop}
    (l : host col H G x y) (r : host col H F x y) (eq : ∀ z, S z ↔ T z) :
    net col H G S x y ↔ net col H F T x y := by
  have a : S = T := funext fun i => propext (eq i)
  subst T
  rcases x with ((_ | x)|_)|_ <;> rcases y with ((_ | y)|_)|_ <;> first
    | exact Iff.rfl
    | exact ⟨fun _ => r,fun _ => l⟩

theorem edit (F : Dig V) (x y : Point col H) :
    (¬ (host col H G x y ↔ host col H F x y)) ↔
    ∃ i j, x = port col H i ∧ y = port col H j ∧ ¬ (G i j ↔ F i j) := by
  rcases x with ((_ | x)|_)|_ <;> rcases y with ((_ | y)|_)|_ <;>
    simp [host,net,port,glue,star]
end PartCone
