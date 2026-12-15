import PartOnline

/- Three parts suffice for a hard fixed-edge query on updates that do
   not create even one triangle on any negative instance. -/
namespace PartProbe
open Part PartCore Online SilentCore BlockTools
open PartCore.Color
open Cone (Many)
open TriangleBlock (Sym)
variable {X : Type} {G : Dig X} {c : X → Color} {x y : X}

abbrev two (_ : Color) := 2

theorem greatestT : OK c G (truss c G two) two := by
  constructor
  · rintro i j ⟨D,m,h⟩
    exact ⟨_,h.1 _ _ m,h⟩
  constructor
  · rintro i j ⟨D,m,h⟩
    exact h.2.1 _ _ m
  rintro i j ⟨D,m,h⟩ k a b
  exact mono (fun z u => ⟨⟨_,u.1,h⟩,⟨_,u.2.1,h⟩,u.2.2⟩) (h.2.2 _ _ m k a b)

theorem supported (s : Sym G) (e : G x y)
    (h : ∀ k, c x ≠ k → c y ≠ k →
      Many 2 (fun z => truss c G two x z ∧ truss c G two y z ∧ c z = k)) :
    truss c G two x y := by
  let D := fun i j => truss c G two i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  have l : ∀ i j, truss c G two i j → D i j := fun _ _ p => .inl p
  have g := greatestT (c:=c) (G:=G)
  refine ⟨D,.inr (.inl ⟨rfl,rfl⟩),?_,?_,?_⟩
  · intro i j a
    exact a.elim (fun p => .inl (g.1 _ _ p)) (fun p =>
      .inr (p.elim (fun q => .inr q.symm) (fun q => .inl q.symm)))
  · rintro i j (p|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact g.2.1 _ _ p
    · exact e
    · exact s _ _ e
  rintro i j (p|⟨rfl,rfl⟩|⟨rfl,rfl⟩) k a b
  · exact mono (fun z u => ⟨l _ _ u.1,l _ _ u.2.1,u.2.2⟩) (g.2.2 _ _ p k a b)
  · exact mono (fun z u => ⟨l _ _ u.1,l _ _ u.2.1,u.2.2⟩) (h k a b)
  · exact mono (fun z u => ⟨l _ _ u.2.1,l _ _ u.1,u.2.2⟩) (h k b a)

theorem twice {P : X → Prop} (f : Bool → X) (n : f false ≠ f true)
    (h : ∀ b, P (f b)) : Many 2 P := by
  refine ⟨fun i => f (decide (i.val = 0)),fun _ => h _,?_⟩
  intro i j
  by_cases a : i.val = 0 <;> by_cases b : j.val = 0 <;>
    simp [a,b,n,Ne.symm n] <;> omega

theorem rectangle (f : Color → Bool → X) (paint : ∀ d i, c (f d i) = d)
    (n : ∀ d, f d false ≠ f d true)
    (link : ∀ d r, d ≠ r → ∀ i j, G (f d i) (f r j))
    (d r : Color) (ne : d ≠ r) (i j : Bool) : truss c G two (f d i) (f r j) := by
  let D := fun x y => ∃ p q a b, p ≠ q ∧ x = f p a ∧ y = f q b
  refine ⟨D,⟨d,r,i,j,ne,rfl,rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨p,q,a,b,h,rfl,rfl⟩
    exact ⟨q,p,b,a,Ne.symm h,rfl,rfl⟩
  · rintro _ _ ⟨p,q,a,b,h,rfl,rfl⟩
    exact link _ _ h _ _
  rintro _ _ ⟨p,q,a,b,h,rfl,rfl⟩ k u w
  rw [paint] at u w
  exact twice _ (n k) (fun j =>
    ⟨⟨p,k,a,j,u,rfl,rfl⟩,⟨q,k,b,j,w,rfl,rfl⟩,paint _ _⟩)

inductive Point (d : Nat)
  | row (i : Idx d) (b : Bool)
  | aux (b : Bool)
  | column (i : Idx d) (b : Bool)
  | anchor (b : Bool)
  | backUp (b : Bool)
open Point
variable {d : Nat} {M : Matrix d} {u v : Vec d}

def hue : Point d → Color
  | .row .. | .aux .. => A
  | .column .. => B
  | _ => C

def adj (M : Matrix d) (u v : Vec d) : Dig (Point d)
  | .row i _, .column j _ | .column j _, .row i _ => M i j
  | .row i _, .anchor b | .anchor b, .row i _ => b = false ∨ u i
  | .column j _, .anchor b | .anchor b, .column j _ => b = false ∨ v j
  | .column .., .aux .. | .aux .., .column .. => True
  | .column .., .backUp .. | .backUp .., .column .. => True
  | .aux .., .backUp .. | .backUp .., .aux .. => True
  | .aux b, .anchor a | .anchor a, .aux b => b = false ∧ a = false
  | _, _ => False

theorem symmetric : Sym (adj M u v) := by
  intro x y; cases x <;> cases y <;> simp [adj]

theorem proper : Proper hue (adj M u v) := by
  intro x y; cases x <;> cases y <;> simp [adj,hue]

abbrev detected (M : Matrix d) (u v : Vec d) :=
  truss hue (adj M u v) two (.aux false) (.anchor false)

theorem build (h : yes M u v) : detected M u v := by
  obtain ⟨i,j,a,b,c⟩ := h
  apply supported symmetric (show adj M u v (.aux false) (.anchor false) from ⟨rfl,rfl⟩)
  intro k l r
  have e : k = B := by cases k <;> simp [hue] at l r ⊢
  subst k
  apply twice (.column j) (by simp)
  intro z
  let left : Color → Bool → Point d
    | A => .aux
    | B => .column j
    | C => .backUp
  let right : Color → Bool → Point d
    | A => .row i
    | B => .column j
    | C => .anchor
  refine ⟨rectangle left ?_ ?_ ?_ A B (by decide) false z,
    rectangle right ?_ ?_ ?_ C B (by decide) false z,rfl⟩
  · intro p q; cases p <;> rfl
  · intro p; cases p <;> simp [left]
  · intro p q; cases p <;> cases q <;> simp [left,adj]
  · intro p q; cases p <;> rfl
  · intro p; cases p <;> simp [right]
  · intro p q; cases p <;> cases q <;> simp [right,adj,a,b,c]

theorem other {P : X → Prop} (m : Many 2 P) (z : X) : ∃ w, P w ∧ w ≠ z := by
  apply Classical.byContradiction
  intro no
  have bad := single z m (fun w p => Classical.byContradiction fun e => no ⟨w,p,e⟩)
  omega

theorem readout : detected M u v ↔ yes M u v := by
  refine ⟨?_,build⟩
  rintro ⟨D,m,h⟩
  obtain ⟨z,_,p,eq⟩ := get (k:=2) (by decide) (h.2.2 _ _ m B (by simp [hue]) (by simp [hue]))
  cases z <;> simp [hue] at eq
  obtain ⟨x,⟨r,s,e⟩,n⟩ := other (h.2.2 _ _ p A (by simp [hue]) (by simp [hue])) (.aux false)
  have a := h.2.1 _ _ r
  cases x <;> simp [hue,adj] at e a n
  case aux z => simp [n] at a
  obtain ⟨y,⟨g,w,l⟩,q⟩ := other (h.2.2 _ _ s C (by simp [hue]) (by simp [hue])) (.anchor false)
  have ab := h.2.1 _ _ s
  have vg := h.2.1 _ _ g
  have uw := h.2.1 _ _ w
  cases y <;> simp [hue,adj] at l q uw vg
  simp [q] at uw vg
  exact ⟨_,_,uw,ab,vg⟩

abbrev start (M : Matrix d) := adj M (fun _ => False) (fun _ => False)

theorem static {x y : Point d} (g : adj M u v x y)
    (a : x ≠ .anchor true) (b : y ≠ .anchor true) : start M x y := by
  cases x <;> cases y <;> simp [start,adj] at g a b ⊢ <;> simp_all

theorem noFan (n : ¬yes M u v) (x y : Point d)
    (a : adj M u v (.anchor true) x) (b : adj M u v (.anchor true) y) :
    ¬adj M u v x y := by
  cases x <;> cases y <;> simp [adj] at a b ⊢
  · exact fun h => n ⟨_,_,a,h,b⟩
  · exact fun h => n ⟨_,_,b,h,a⟩

/- Applies to every intermediate subset of the atomic insertions,
   including partially inserted pairs of clones. -/
theorem silent (n : ¬yes M u v) {F : Dig (Point d)}
    (l : ∀ x y, start M x y → F x y) (r : ∀ x y, F x y → adj M u v x y)
    (s : Color → Nat) (pt : Positive s) (x y : Point d) :
    truss hue F s x y ↔ truss hue (start M) s x y := by
  constructor
  · rintro ⟨D,m,h⟩
    have miss : ∀ z, ¬D (.anchor true) z := by
      intro z e
      obtain ⟨k,a,b⟩ := PartOnline.parts (hue (.anchor true : Point d)) (hue z)
      obtain ⟨w,p,q,_⟩ := get (pt k) (h.2.2 _ _ e k a b)
      exact noFan n z w (r _ _ (h.2.1 _ _ e)) (r _ _ (h.2.1 _ _ p)) (r _ _ (h.2.1 _ _ q))
    refine ⟨D,m,h.1,?_,h.2.2⟩
    intro i j e
    exact static (r _ _ (h.2.1 _ _ e)) (by rintro rfl; exact miss _ e)
      (by rintro rfl; exact miss _ (h.1 _ _ e))
  · rintro ⟨D,m,h⟩
    exact ⟨D,m,h.1,fun _ _ e => l _ _ (h.2.1 _ _ e),h.2.2⟩

theorem change :
    (¬∀ s, Positive s → ∀ i j, start M i j →
      (truss hue (start M) s i j ↔ truss hue (adj M u v) s i j)) ↔ yes M u v := by
  constructor
  · intro w
    apply Classical.byContradiction
    intro n
    have l : ∀ x y, start M x y → adj M u v x y := by
      intro x y; cases x <;> cases y <;> simp [start,adj] <;> grind
    exact w (fun s p i j _ => (silent n l (fun _ _ e => e) s p i j).symm)
  intro a h
  have b := (h two (fun _ => by simp [two]) (.aux false) (.anchor false) ⟨rfl,rfl⟩).mpr (build a)
  obtain ⟨_,_,e,_⟩ := readout.mp b
  exact e
end PartProbe
