import OnlineDAG
import ButterflyCap
import SilentTruss

namespace Online
open SilentCore SilentCones
variable {d : Nat} {M : Matrix d} {u v : Vec d}

abbrev envelope (M : Matrix d) := graph (allOn M)
abbrev directed (M : Matrix d) := left (allOn M)
abbrev triGraph (M : Matrix d) (D : Dig (Site d)) := TriangleCap.host (envelope M) 3 (graph D)
abbrev biGraph (M : Matrix d) (D : Dig (Site d)) := ButterflyCap.host (directed M) 3 (left D)
abbrev sPort (d : Nat) : Vertex (Site d) := (false,source d,0)

def coreYes (D : Dig (Site d)) := Core (graph D) (sPort d)
def triangleYes (M : Matrix d) (D : Dig (Site d)) :=
  Cone.edgeAt (triGraph M D) 3 (TriangleCap.hub _ _) (TriangleCap.port _ _ (sPort d))
def butterflyYes (M : Matrix d) (D : Dig (Site d)) :=
  ButterflyBlock.atLevel (biGraph M D) 3 (ButterflyCap.hub _ _) (ButterflyCap.port _ _ (sPort d))

theorem frameGraph (M : Matrix d) (u v : Vec d) (p : Nat) :
    ∀ x y, graph (frame M u v p) x y → envelope M x y :=
  (SilentTruss.host (inside M u v p)).sub

theorem frameLeft (M : Matrix d) (u v : Vec d) (p : Nat) :
    ∀ x y, left (frame M u v p) x y → directed M x y :=
  fun x y h => ⟨h.1,frameGraph M u v p x y h.2⟩

theorem answers (M : Matrix d) (u v : Vec d) :
    let D := frame M u v (slots d + 1)
    (coreYes D ↔ yes M u v) ∧
    (triangleYes M D ↔ yes M u v) ∧
    (butterflyYes M D ↔ yes M u v) := by
  have inc := frameGraph M u v (slots d+1)
  have orientedInc := frameLeft M u v (slots d+1)
  simp only [frame,if_neg (Nat.not_succ_le_self _),final] at inc orientedInc ⊢
  exact ⟨(SilentCore.query order bounded outThin inThin noOut noIn).2.1.trans Online.query,
    (TriangleCap.backQuery order bounded outThin inThin noOut noIn inc).1.trans Online.query,
    (ButterflyCap.backQuery (oriented _) order bounded outThin inThin noOut noIn
      orientedInc).1.trans Online.query⟩

/-- All coordinates, and all common physical edges, at two arbitrary frames. -/
structure Frozen (M : Matrix d) (A B : Dig (Site d)) : Prop where
  vertices : ∀ x k, Cone.coreAt (graph A) k x ↔ Cone.coreAt (graph B) k x
  triangles : ∀ x y, triGraph M A x y → triGraph M B x y → ∀ k,
    Cone.edgeAt (triGraph M A) k x y ↔ Cone.edgeAt (triGraph M B) k x y
  butterflies : ∀ x y, biGraph M A x y → biGraph M B x y → ∀ k,
    ButterflyBlock.atLevel (biGraph M A) k x y ↔ ButterflyBlock.atLevel (biGraph M B) k x y

theorem allFrozen (M : Matrix d) (u v : Vec d) (p q : Nat)
    (h : (p ≤ slots d ∧ q ≤ slots d) ∨ ¬yes M u v) :
    Frozen M (frame M u v p) (frame M u v q) := by
  have a := prefixTwo M u v p (h.imp_left And.left)
  have b := prefixTwo M u v q (h.imp_left And.right)
  exact ⟨fun x k => (TriangleCap.twoLevels a k x).trans (TriangleCap.twoLevels b k x).symm,
    TriangleCap.frozen (frameGraph _ _ _ _) (frameGraph _ _ _ _) a b,
    ButterflyCap.frozen (oriented _) (frameLeft _ _ _ _) (frameLeft _ _ _ _) a b⟩

/- Each non-idle slot adds one undirected edge (or one matrix entry).
   Both the endpoints and the unchanged complement are specified. -/
def Adds {V : Type} (G F : Dig V) (x y : V) :=
  ¬G x y ∧ ∀ a b, F a b ↔ G a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
def AddsCell {R C : Type} (G F : ButterflyBlock.Mat R C) (x : R) (y : C) :=
  ¬G x y ∧ ∀ a b, F a b ↔ G a b ∨ (a = x ∧ b = y)

variable {V : Type} {A B : Dig V}
abbrev lhs (t : V) : Vertex V := (false,t,0)
abbrev rhs (s : V) : Vertex V := (true,s,0)
theorem liftArc {s t : V} (n : ¬ A t s) :
    Adds (graph A) (graph (back A s t)) (lhs t) (rhs s) :=
  ⟨by simp [graph,lhs,rhs,SilentCore.row,n],oneEdge⟩

theorem liftLeft {s t : V} (n : ¬ A t s) :
    AddsCell (left A) (left (back A s t)) (lhs t) (rhs s) := by
  refine ⟨fun h => (liftArc n).1 h.2,?_⟩
  intro a b
  simp only [left,oneEdge,lhs,rhs]
  constructor
  · rintro ⟨p,h|h|⟨rfl,_⟩⟩
    · exact .inl ⟨p,h⟩
    · exact .inr h
    · contradiction
  · rintro (⟨p,h⟩|⟨rfl,rfl⟩)
    · exact ⟨p,.inl h⟩
    · exact ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem liftTriangle {x y : V} (h : Adds A B x y) (H : Dig V) :
    Adds (TriangleCap.host H 3 A) (TriangleCap.host H 3 B)
      (TriangleCap.port H 3 x) (TriangleCap.port H 3 y) := by
  refine ⟨h.1,?_⟩
  intro a b
  by_cases ex : ∃ u v, a = TriangleCap.port H 3 u ∧ b = TriangleCap.port H 3 v
  · obtain ⟨u,v,rfl,rfl⟩ := ex
    simpa [TriangleCap.host,TriangleCap.port,TriangleCap.net,TriangleBlock.glue,
      TriangleCap.star] using h.2 u v
  have eq : TriangleCap.host H 3 A a b ↔ TriangleCap.host H 3 B a b := by
    apply Classical.byContradiction
    intro no
    obtain ⟨u,v,p,q,_⟩ := (TriangleCap.edit _ _ _ _ a b).mp no
    exact ex ⟨u,v,p,q⟩
  exact ⟨fun m => .inl (eq.mpr m),fun m => eq.mp (m.resolve_right fun z =>
    z.elim (fun g => ex ⟨x,y,g⟩) (fun g => ex ⟨y,x,g⟩))⟩

theorem liftButterfly {H : Dig V} (o : ButterflyCone.Oriented H)
    (e : ButterflyBlock.Mark H) (h : AddsCell A B e.val.1 e.val.2) :
    AddsCell (ButterflyCap.host H 3 A) (ButterflyCap.host H 3 B)
      (ButterflyCap.row 3 e) (ButterflyCap.port H 3 e.val.2) := by
  have n := ButterflyCap.distinct o e
  refine ⟨fun p => h.1 ((show ButterflyCap.wire H A (fun _ => True) (some e) e.val.2
    from p).resolve_left n).2,?_⟩
  intro a b
  by_cases same : a = ButterflyCap.row 3 e ∧ b = ButterflyCap.port H 3 e.val.2
  · obtain ⟨rfl,rfl⟩ := same
    exact ⟨fun _ => .inr ⟨rfl,rfl⟩,fun _ => Or.inr ⟨rfl,(h.2 _ _).mpr (.inr ⟨rfl,rfl⟩)⟩⟩
  have eq : ButterflyCap.host H 3 A a b ↔ ButterflyCap.host H 3 B a b := by
    apply Classical.byContradiction
    intro no
    obtain ⟨f,rfl,rfl,ne⟩ := (ButterflyCap.edit o _ _ _ a b).mp no
    apply ne
    rw [h.2]
    exact ⟨Or.inl,fun t => t.resolve_right fun z => same (by
      have eq : f = e := Subtype.ext (Prod.ext z.1 z.2)
      subst e; exact ⟨rfl,rfl⟩)⟩
  exact ⟨fun m => .inl (eq.mpr m),fun m => eq.mp (m.resolve_right same)⟩

theorem edits (M : Matrix d) (u v : Vec d) (p : Nat) :
    let A := frame M u v p
    let B := frame M u v (p+1)
    A = B ∨ ∃ e : ButterflyBlock.Mark (directed M),
      Adds (graph A) (graph B) e.val.1 e.val.2 ∧
      Adds (triGraph M A) (triGraph M B) (TriangleCap.port _ _ e.val.1)
        (TriangleCap.port _ _ e.val.2) ∧
      AddsCell (biGraph M A) (biGraph M B) (ButterflyCap.row _ e)
        (ButterflyCap.port _ _ e.val.2) := by
  rcases singleStep M u v p with eq|⟨s,t,n,eq⟩
  · exact .inl eq
  right
  have present : directed M (lhs t) (rhs s) := by
    apply frameLeft M u v (p+1)
    rw [eq]
    exact ((liftLeft n).2 _ _).mpr (.inr ⟨rfl,rfl⟩)
  let e : ButterflyBlock.Mark (directed M) := ⟨(lhs t,rhs s),present⟩
  refine ⟨e,?_⟩
  rw [eq]
  exact ⟨liftArc n,liftTriangle (liftArc n) _,liftButterfly (oriented _) e (liftLeft n)⟩

end Online
