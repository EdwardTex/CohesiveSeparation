import FaceEighteen

namespace FaceOdd
open DeltaFamily FaceCount FaceProduct FaceBranch FaceShadow FaceTriple FaceMix
open FaceCube (used tops join)
open FaceColumns (Rules pair cell)
open Cone Mass
variable {V : Type} {C P : Family V} {D : List V} {X E A : SetOf V}
  {i r s k n m j : Nat}

def rows (C : Family V) (X : SetOf V) := fun W => C W ∧ sub X W

theorem pad (d : Ground D) (rs : r ≤ s)
    (good : ∀ W, C W → P W ∧ num D W = s)
    (occ : occurs C A) (le : num D A+j ≤ r) :
    ∃ Y, sub A Y ∧ occurs C Y ∧ num D Y + j = r := by
  obtain ⟨T,g,l⟩ := occ
  obtain ⟨Y,u,v,t⟩ := fill (r:=r-j) d l (by omega) (by have := (good _ g).2; omega)
  exact ⟨Y,u,⟨T,g,v⟩,by omega⟩

theorem activeCount (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E A) (occ : occurs C A) (le : num D A+j ≤ r) :
    Many (price j) (rows C A) := by
  obtain ⟨Y,u,v,t⟩ := pad d rs good occ le
  exact BlockTools.mono (fun _ z => ⟨z.1,comp u z.2⟩)
    (tree d herP widthP cap rs k3 good rel (comp e u) v t)

theorem dense (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E X) (len : num D X + (2*n+3) = r)
    (few : ¬Many (2*price (2*n+2)) (tops P X))
    (x y : V) (a : used (rows C X) x) (b : used (rows C X) y) :
    ∃ W, rows C X W ∧ W x ∧ W y := by
  have side (v : V) (u : used (rows C X) v) :
      Many (price (2*n+2)) (fun W => rows C X W ∧ W v) := by
    obtain ⟨T,⟨p,l⟩,w⟩ := u
    have g := activeCount (A:=put X v) (j:=2*n+2) d herP widthP cap rs k3 good rel
      (fun _ q => .inl (e _ q)) ⟨T,p,fun _ q => q.elim (l _) (fun a => a.symm ▸ w)⟩
      (by have := FaceDyadic.insertBound d X v; omega)
    exact BlockTools.mono (fun _ t => ⟨⟨t.1,fun _ q => t.2 _ (.inl q)⟩,t.2 _ (.inr rfl)⟩) g
  apply Classical.byContradiction
  intro f
  apply few
  rw [Nat.two_mul]
  have u (W) (t : rows C X W) : tops P X W :=
    ⟨cap W (good _ t.1).1 (good _ t.1).2,t.2⟩
  exact join (side x a) (side y b) (fun W p q => f ⟨W,p.1,p.2,q.2⟩)
    (fun _ t => u _ t.1) (fun _ t => u _ t.1)

theorem baseCase (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E X) (occ : occurs C X) (len : num D X + 3 = r) :
    Many 18 (tops P X) := by
  apply Classical.byContradiction
  intro few
  have rich := dense (n:=0) d herP widthP cap rs k3 good rel e len few
  have ok (W) (t : rows C X W) : maximal P W ∧ sub X W :=
    ⟨cap W (good _ t.1).1 (good _ t.1).2,t.2⟩
  obtain ⟨W,p,j⟩ := occ
  have h := ofWidth d herP widthP ⟨_,(good _ p).1⟩
  have g := activeCount (j:=0) d herP widthP cap rs k3 good rel e
    (show occurs C X from ⟨W,p,j⟩) (by omega)
  apply few
  refine FaceEighteen.bound d herP h ok ⟨fun q => few (BlockTools.mono ok q),?_,?_,?_⟩
    (BlockTools.weaken (by decide : 2 ≤ price 0) g)
  · intro x y i j
    obtain ⟨T,⟨t,l⟩,u,v⟩ := rich x y i j
    let Y := put (put X x) y
    have a : sub Y T := by
      rintro _ ((b|rfl)|rfl)
      · exact l _ b
      · exact u
      exact v
    have m := activeCount (j:=1) d herP widthP cap rs k3 good rel
      (A:=Y) (fun _ b => .inl (.inl (e _ b))) ⟨T,t,a⟩ (by
        have := FaceDyadic.insertBound d X x
        have := FaceDyadic.insertBound d (put X x) y
        dsimp [Y]; omega)
    exact BlockTools.mono (fun _ q => ⟨⟨q.1,fun _ b => q.2 _ (.inl (.inl b))⟩,
      q.2 _ (.inl (.inr rfl)),q.2 _ (.inr rfl)⟩) m
  · rintro x y z ⟨T,⟨t,l⟩,u,v,w⟩
    let Y := put (put (put X x) y) z
    have a : sub Y T := by
      rintro _ (((b|rfl)|rfl)|rfl)
      · exact l _ b
      · exact u
      · exact v
      exact w
    have m := activeCount (j:=0) d herP widthP cap rs k3 good rel
      (A:=Y) (fun _ b => .inl (.inl (.inl (e _ b)))) ⟨T,t,a⟩ (by
        have := FaceDyadic.insertBound d X x
        have := FaceDyadic.insertBound d (put X x) y
        have := FaceDyadic.insertBound d (put (put X x) y) z
        dsimp [Y]; omega)
    exact BlockTools.mono (fun _ q => ⟨⟨q.1,fun _ b => q.2 _ (.inl (.inl (.inl b)))⟩,
      q.2 _ (.inl (.inl (.inr rfl))),q.2 _ (.inl (.inr rfl)),q.2 _ (.inr rfl)⟩) m
  exact fun _ t _ u v => blocker h (fun _ s => (ok _ s).1) t u v

/-- A physical obstruction separates all three families of maximal
    extensions. An absent triple of active rows alone would not suffice. -/
theorem inductionStep (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (good : ∀ W, C W → P W ∧ num D W = s) (rel : relative D E r k C)
    (e : sub E X) (occ : occurs C X) (len : num D X + (2*n+3) = r) :
    Many (2*price (2*n+2)) (tops P X) := by
  induction n generalizing X with
  | zero => exact baseCase d herP widthP cap rs k3 good rel e occ len
  | succ n ih =>
    apply Classical.byContradiction
    intro few
    have rich := dense d herP widthP cap rs k3 good rel e len few
    have g := activeCount (j:=0) d herP widthP cap rs k3 good rel e occ (by omega)
    obtain ⟨A,B,⟨p,l⟩,⟨q,u⟩,ne⟩ := HubTruss.pair (BlockTools.weaken (by decide : 2 ≤ price 0) g)
    have h := ofWidth d herP widthP ⟨_,(good _ p).1⟩
    have bad : ∃ x y z, used (rows C X) x ∧ used (rows C X) y ∧ used (rows C X) z ∧
        ¬occurs3 P x y z := by
      apply Classical.byContradiction
      intro no
      have f := h (used (rows C X)) (fun x y z i j m =>
        Classical.byContradiction fun a => no ⟨_,_,_,i,j,m,a⟩)
      have ha := cap _ (good A p).1 (good A p).2
      have hb := cap _ (good B q).1 (good B q).2
      exact ne (antisym (fun _ a => hb.2 _ f (fun _ i => ⟨_,⟨q,u⟩,i⟩) _ ⟨_,⟨p,l⟩,a⟩)
        (fun _ b => ha.2 _ f (fun _ i => ⟨_,⟨p,l⟩,i⟩) _ ⟨_,⟨q,u⟩,b⟩))
    obtain ⟨x,y,z,i,j,k',b⟩ := bad
    let branch := fun x y W => tops P X W ∧ W x ∧ W y
    let cost := 2*price (2*n+2)
    have binds (v w) (t : used (rows C X) v) (o : used (rows C X) w) :
        Many cost (branch v w) := by
      obtain ⟨T,⟨r',c⟩,m,f⟩ := rich v w t o
      have a : sub (put (put X v) w) T := by
        rintro _ ((h|rfl)|rfl)
        · exact c _ h
        · exact m
        exact f
      obtain ⟨Y,s',occY,size⟩ := pad (j:=2*n+3) d rs good ⟨_,r',a⟩ (by
        have := FaceDyadic.insertBound d X v
        have := FaceDyadic.insertBound d (put X v) w
        omega)
      have rY := ih (X:=Y) (fun _ a => s' _ (.inl (.inl (e _ a)))) occY size
      exact BlockTools.mono (fun _ a => ⟨⟨a.1,fun _ p => a.2 _ (s' _ (.inl (.inl p)))⟩,
        a.2 _ (s' _ (.inl (.inr rfl))),a.2 _ (s' _ (.inr rfl))⟩) rY
    have both : Many (cost+cost) (fun W => tops P X W ∧ W x) :=
      join (binds x y i j) (binds x z i k') (fun _ a q => b ⟨_,a.1.1.1,a.2.1,a.2.2,q.2.2⟩)
        (fun _ a => ⟨a.1,a.2.1⟩) (fun _ a => ⟨a.1,a.2.1⟩)
    have all : Many (cost+cost+cost) (tops P X) :=
      join both (binds y z j k') (fun _ a q => b ⟨_,a.1.1.1,a.2,q.2.1,q.2.2⟩)
        (fun _ a => a.1) (fun _ a => a.1)
    apply few
    rw [Nat.mul_succ,price]
    exact BlockTools.weaken (by dsimp [cost]; omega) all

theorem localBound (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (len : num D E + (2*n+3) = r) (f : feasible D E r s k P) :
    Many (2*3^(n+2)) (birth P E) := by
  obtain ⟨C,⟨W,c⟩,a,t⟩ := f
  have y := inductionStep d herP widthP cap rs k3 (fun _ q => (a _ q).2) t
    (reflSub E) ⟨W,c,(a W c).1⟩ len
  rw [←Nat.mul_succ,(values _).1,←Nat.pow_succ'] at y
  exact BlockTools.mono (fun _ u => birthIff.mpr u) y

theorem promotion (d : Ground D) (herP : hereditary P) (widthP : bounded D 3 P)
    (cap : top P D s) (rs : r ≤ s) (k3 : 3 ≤ k)
    (len : num D E + (2*n+3) = r) (g : gain P D E r s k) :
    Many (2*3^(n+2)) (birth P E) :=
  localBound d herP widthP cap rs k3 len (extract herP g)
end FaceOdd
