import FaceShadow

/- A copy changes exactly one anchor. A subface remembers the index
   of its copy precisely when it uses the substituted point. -/
namespace FaceCopies
open DeltaFamily FaceCount FaceBranch Cone Incidence Mass
open scoped Classical
variable {V J : Type} {D : List V} {E W X T : SetOf V}
  {L H C : Family V} {f : J → V} {k i : Nat}

abbrev Node (V J : Type) := Option J × SetOf V

noncomputable def tag (f : J → V) : Option J → SetOf V → Option J
  | none, _ => none
  | some j, X => if X (f j) then some j else none

theorem privateIff {a : Option J} {j : J} :
    tag f a X = some j ↔ a = some j ∧ X (f j) := by
  cases a with
  | none => simp [tag]
  | some l =>
    by_cases h : X (f l)
    · simp [tag,h]; intro e; exact e ▸ h
    simp [tag,h]; intro e; exact e ▸ h

def meet (E X : SetOf V) := ∃ z, E z ∧ X z

/-- Moving an anchor to a specified index preserves the entire column
    of the incidence matrix on the local witnesses. -/
theorem swap (d : Ground D) (all : ∀ Y, L Y → sub E Y) (t : meet E X)
    {v : V} (e : E v) :
    ∃ Z, num D Z = num D X ∧ Z v ∧ ∀ Y, L Y → (sub Z Y ↔ sub X Y) := by
  by_cases g : X v
  · exact ⟨X,rfl,g,fun _ _ => Iff.rfl⟩
  obtain ⟨u,a,b⟩ := t
  let Z := drop (put X v) u
  have m : num D Z + 1 = num D (put X v) :=
    FrozenBound.minus d.nd _ _ (d.all u) (.inl b)
  rw [plus d _ g] at m
  refine ⟨Z,by omega,⟨.inr rfl,fun q => g (q.symm ▸ b)⟩,?_⟩
  intro Y y
  constructor
  · intro z w p
    by_cases h : w = u
    · exact h.symm ▸ all Y y u a
    exact z _ ⟨.inl p,h⟩
  exact fun h _ q => q.1.elim (h _) (fun n => n.symm ▸ all Y y _ e)

def joins (D : List V) (f : J → V) (i : Nat) (x w : Node V J) :=
  num D x.2 = i ∧ sub x.2 w.2 ∧ tag f w.1 x.2 = x.1

def allowed (on : Prop) (a : Option J) := a ≠ none ∨ on

def space (L : Family V) (on : Prop) (w : Node V J) :=
  L w.2 ∧ allowed on w.1

def sheet (D : List V) (f : J → V) (L : Family V) (i : Nat) (on : Prop) :
    Graph (Node V J) (Node V J) :=
  ⟨fun x => ∃ w, space L on w ∧ joins D f i x w,space L on,joins D f i⟩

def lit (G : Graph (Node V J) (Node V J)) (k : Nat) (w : Node V J) :=
  G.wit w ∧ ∀ x, G.edge x w → live G k x

def closed (D : List V) (f : J → V) (i k : Nat) (R : SetOf (Node V J)) :=
  ∀ w, R w → ∀ x, joins D f i x w →
    Many k (fun u => R u ∧ joins D f i x u)

variable {R : SetOf (Node V J)} {on : Prop} {w : Node V J}

theorem project : closed D f i k (lit (sheet D f L i on) k) := by
  intro w m x a
  exact BlockTools.mono (fun _ u => ⟨⟨u.1,u.2.2⟩,u.2.1⟩) (greatest _ (m.2 _ a)).2

theorem realize (h : closed D f i k R) (valid : sub R (space L on)) (m : R w) :
    lit (sheet D f L i on) k w := by
  let S := fun x => ∃ v, R v ∧ joins D f i x v
  have g : good (sheet D f L i on) k S := by
    rintro x ⟨v,t,u⟩
    exact ⟨⟨v,valid _ t,u⟩,BlockTools.mono (fun y p =>
      ⟨valid _ p.1,p.2,fun _ e => ⟨y,p.1,e⟩⟩) (h _ t _ u)⟩
  exact ⟨valid _ m,fun _ u => ⟨S,g,w,m,u⟩⟩

def shapes (R : SetOf (Node V J)) (W : SetOf V) := ∃ a, R (a,W)

/-- Every face involving an anchor needs k distinct *shapes*, even in
    the original sheet where witnesses from other copies may contribute. -/
theorem distinct (d : Ground D) (site : ∀ j, E (f j))
    (all : ∀ W, shapes R W → sub E W) (h : closed D f i k R)
    (occ : shapes R W) (n : num D X = i) (u : sub X W) (m : meet E X) :
    Many k (fun Y => shapes R Y ∧ sub X Y) := by
  by_cases b : ∃ j Y, R (some j,Y) ∧ sub X Y
  · obtain ⟨j,Y,g,t⟩ := b
    obtain ⟨Z,z,a,c⟩ := swap d all m (site j)
    have q := h _ g (some j,Z) ⟨z.trans n,(c Y ⟨_,g⟩).mpr t,privateIff.mpr ⟨rfl,a⟩⟩
    obtain ⟨p,l,r⟩ := q
    refine ⟨fun y => (p y).2,fun y => ⟨⟨_,(l y).1⟩,
      (c _ ⟨_,(l y).1⟩).mp (l y).2.2.1⟩,?_⟩
    exact fun x y e => r _ _ (Prod.ext ((privateIff.mp (l x).2.2.2).1.trans
      (privateIff.mp (l y).2.2.2).1.symm) e)
  have only (v : Node V J) (a : R v) (t : sub X v.2) : v.1 = none := by
    rcases v with ⟨_|j,Y⟩
    · rfl
    exact (b ⟨j,Y,a,t⟩).elim
  obtain ⟨l,g⟩ := occ
  obtain ⟨p,a,c⟩ := h _ g (tag f l X,X) ⟨n,u,rfl⟩
  exact ⟨fun y => (p y).2,fun y => ⟨⟨_,(a y).1⟩,(a y).2.2.1⟩,
    fun x y e => c _ _ (Prod.ext ((only _ (a x).1 (a x).2.2.1).trans
      (only _ (a y).1 (a y).2.2.1).symm) e)⟩

/-- On exterior-only faces, contributions from all present copies count.
    On the others, the same shape can be used only once. -/
def reduced (D : List V) (E : SetOf V) (i k : Nat) (J : Type) (on : Prop) (H : Family V) :=
  ∀ W, H W → ∀ X, num D X = i → sub X W →
    (meet E X → Many k (fun Y => H Y ∧ sub X Y)) ∧
    (¬meet E X → Many k (fun v : Node V J => space H on v ∧ sub X v.2))

theorem compress (d : Ground D) (site : ∀ j, E (f j))
    (all : ∀ W, L W → sub E W) (h : closed D f i k R)
    (g : sub R (space L on)) :
    reduced D E i k J on (shapes R) := by
  have t : ∀ W, shapes R W → sub E W := by
    rintro W ⟨_,b⟩
    exact all _ (g _ b).1
  intro W c X n u
  refine ⟨distinct d site t h c n u,fun _ => ?_⟩
  obtain ⟨a,b⟩ := c
  exact BlockTools.mono (fun v e => ⟨⟨⟨_,e.1⟩,(g _ e.1).2⟩,e.2.2.1⟩)
    (h _ b (tag f a X,X) ⟨n,u,rfl⟩)

theorem expand (site : ∀ j, E (f j)) (h : reduced D E i k J on H) :
    closed D f i k (space H on) := by
  intro w a x t
  obtain ⟨n,u,m⟩ := t
  have g := h _ a.1 _ n u
  by_cases y : meet E x.2
  · obtain ⟨p,b,c⟩ := g.1 y
    exact ⟨fun l => (w.1,p l),fun l => ⟨⟨(b l).1,a.2⟩,n,(b l).2,m⟩,
      fun _ _ e => c _ _ (congrArg Prod.snd e)⟩
  have z (l : Option J) : tag f l x.2 = none := by
    cases l with
    | none => rfl
    | some j => simp [tag,show ¬x.2 (f j) from fun e => y ⟨_,site j,e⟩]
  exact BlockTools.mono (fun v b =>
    ⟨b.1,n,b.2,(z v.1).trans ((z w.1).symm.trans m)⟩) (g.2 y)

theorem exactSheet (d : Ground D) (site : ∀ j, E (f j))
    (all : ∀ W, L W → sub E W) (a : allowed on w.1) :
    lit (sheet D f L i on) k w ↔
      ∃ H, sub H L ∧ reduced D E i k J on H ∧ H w.2 := by
  constructor
  · intro l
    refine ⟨shapes (lit (sheet D f L i on) k),?_,
      compress d site all project (fun _ t => t.1),_,l⟩
    rintro W ⟨b,t⟩
    exact t.1.1
  rintro ⟨H,j,g,m⟩
  exact realize (expand site g) (fun _ t => ⟨j _ t.1,t.2⟩) ⟨m,a⟩

theorem enough (slots : Many k (fun _ : J => True))
    (h : reduced D E i k J True H) : reduced D E i k J False H := by
  intro W a X n g
  obtain ⟨f,_,j⟩ := slots
  exact ⟨(h _ a _ n g).1,fun _ =>
    ⟨fun b => (some (f b),W),fun _ => ⟨⟨a,.inl (by simp)⟩,g⟩,
      fun _ _ e => j _ _ (Option.some.inj (congrArg Prod.fst e))⟩⟩

theorem bound (d : Ground D) (pos : 0 < i)
    (has : ∃ z, E z) (size : ∀ W, L W → sub E W ∧ i ≤ num D W)
    (g : reduced D E i k J on H) (t : sub H L) (m : H W) :
    Many k L := by
  obtain ⟨z,a⟩ := has
  have ⟨p,b⟩ := size W (t _ m)
  have le := Mass.solo (P:=fun x => x=z) d.nd (x:=z) (fun _ _ e => e)
  obtain ⟨X,h,u,n⟩ := fill d (A:=fun x => x=z)
    (fun _ e => e.symm ▸ p z a) (Nat.le_trans le pos) b
  exact BlockTools.mono (fun _ e => t _ e.1) ((g _ m _ n u).1 ⟨z,a,h _ rfl⟩)

theorem insertion (D : List V) (f : J → V) (L : Family V) (i : Nat) :
    Extends (sheet D f L i False) (sheet D f L i True) := by
  have m : sub (space L (J:=J) False) (space L True) :=
    fun _ t => ⟨t.1,.inr trivial⟩
  exact ⟨fun _ e => e.elim fun w t => ⟨w,m w t.1,t.2⟩,m,
    fun _ _ _ => Iff.rfl,fun w t _ e => ⟨w,t,e⟩⟩

/-- When there are at least as many slots as shapes, all objects
    already touched by some witness retain their membership. -/
theorem freeze (d : Ground D) (pos : 0 < i) (has : ∃ z, E z)
    (site : ∀ j, E (f j))
    (size : ∀ W, L W → sub E W ∧ i ≤ num D W)
    (slots : ∀ n, Many n L → Many n (fun _ : J => True))
    {x : Node V J} (old : (sheet D f L i False).obj x) :
    live (sheet D f L i True) k x ↔ live (sheet D f L i False) k x := by
  have all := fun W l => (size W l).1
  refine ⟨fun l => Classical.byContradiction fun no => ?_,lift (insertion D f L i)⟩
  obtain ⟨a,v,pre,dead,fresh,b⟩ := (boundary (insertion D f L i)).mp ⟨x,old,l,no⟩
  have orig : v.1 = none := Classical.byContradiction fun n => fresh ⟨b.1.1,.inl n⟩
  have tag0 : a.1 = none := by rw [←b.2.1.2.2,orig]; rfl
  have j : ∃ j, ¬a.2 (f j) := by
    obtain ⟨u,m,h⟩ := pre
    rcases u with ⟨_|j,Y⟩
    · exact (m.2.elim (fun q => q rfl) id).elim
    refine ⟨j,fun q => ?_⟩
    have y : tag f (some j) a.2 = none := h.2.2.trans tag0
    rw [privateIff.mpr ⟨rfl,q⟩] at y
    contradiction
  obtain ⟨j,u⟩ := j
  obtain ⟨H,t,g,m⟩ := (exactSheet (k:=k) d site all b.1.2).mp ⟨b.1,b.2.2⟩
  have c : lit (sheet D f L i False) k (some j,v.2) :=
    (exactSheet d site all (.inl (by simp))).mpr
      ⟨H,t,enough (slots k (bound d pos has size g t m)) g,m⟩
  exact dead (c.2 a ⟨b.2.1.1,b.2.1.2.1,by simp [tag,u,tag0]⟩)

theorem covered (cover : ∀ z, E z → ∃ j, f j = z) (old : ¬sub E X)
    (m : L W) (n : num D X = i) (u : sub X W) :
    (sheet D f L i False).obj (none,X) := by
  obtain ⟨z,nz⟩ := Classical.not_forall.mp old
  obtain ⟨e,t⟩ := Classical.not_imp.mp nz
  obtain ⟨j,b⟩ := cover z e
  exact ⟨(some j,W),⟨m,.inl (by simp)⟩,n,u,by simp [tag,b,t]⟩

/-- At the target rank the rest of the host can supply arbitrary
    support to untagged objects, but it never touches a private point. -/
def privateClosed (D : List V) (f : J → V) (i k : Nat) (R : SetOf (Node V J)) :=
  ∀ j W, R (some j,W) → ∀ Z, num D Z = i → sub Z W → Z (f j) →
    Many k (fun u => R u ∧ joins D f i (some j,Z) u)

theorem privateCount (h : privateClosed D f i k R) {j : J} (m : R (some j,W))
    (n : num D X = i) (s : sub X W) (t : X (f j)) :
    Many k (fun Y => R (some j,Y) ∧ sub X Y) := by
  obtain ⟨p,g,u⟩ := h j W m X n s t
  have z (l) : (p l).1 = some j := (privateIff.mp (g l).2.2.2).1
  refine ⟨fun l => (p l).2,fun l => ⟨?_,(g l).2.2.1⟩,?_⟩
  · rw [←z l]; exact (g l).1
  exact fun a b e => u _ _ (Prod.ext ((z a).trans (z b).symm) e)

theorem privateRelative (h : privateClosed D f i k R) (site : ∀ j, E (f j)) (j : J) :
    relative D E i k (fun W => R (some j,W)) :=
  fun _ m _ u v n => privateCount h m n v (u _ (site _))

/-- A port meeting an anchor cannot receive support from any private
    copy at the target level. C is the greatest relative family. -/
theorem blocked (d : Ground D) (site : ∀ j, E (f j))
    (all : ∀ W, L W → sub E W)
    (great : ∀ F, sub F L → relative D E i k F → sub F C)
    (n : num D T = i) (m : meet E T) (few : ¬Many k (fun W => C W ∧ sub T W))
    (h : privateClosed D f i k R) (valid : sub (shapes R) L)
    {j : J} (active : R (some j,W)) : ¬sub T W := by
  intro t
  obtain ⟨Z,z,a,c⟩ := swap d all m (site j)
  have g := great _ (fun _ u => valid _ ⟨some j,u⟩) (privateRelative h site j)
  apply few
  exact BlockTools.mono (fun Y b => ⟨g Y b.1,(c Y (valid _ ⟨_,b.1⟩)).mp b.2⟩)
    (privateCount h active (z.trans n) ((c W (valid _ ⟨_,active⟩)).mpr t) a)

theorem protectedPort {p s : Nat} (d : Ground D) (q : FaceShadow.uniform D p L)
    (e : num D E = p) (cap : top L D s) (opt : FaceShadow.minimal D p E i s k L)
    (g : ∀ W, C W → sub E W ∧ L W ∧ num D W = s)
    (rel : relative D E i k C) (w : ∃ W, C W)
    (pr : p ≤ i) (rs : i ≤ s) (k2 : 2 ≤ k) {x y : V} (u : E x) (v : E y) (ne : y ≠ x)
    (site : ∀ j, E (f j))
    (great : ∀ F, sub F (fun W => sub E W ∧ L W ∧ num D W = s) →
      relative D E i k F → sub F C) :
    ∃ T, num D T = i ∧ ¬sub E T ∧ (∃ W, C W ∧ sub T W) ∧
      ¬Many k (fun W => C W ∧ sub T W) ∧
      ∀ R, privateClosed D f i k R →
        sub (shapes R) (fun W => sub E W ∧ L W ∧ num D W = s) →
          ∀ j W, R (some j,W) → ¬sub T W := by
  obtain ⟨T,n,a,b,t,sparse⟩ := FaceShadow.interface d q e cap opt g rel w pr rs k2 u
  exact ⟨T,n,a,t,sparse,fun _ h valid _ _ active =>
    blocked d site (fun _ t => t.1) great n ⟨y,v,b _ ⟨v,ne⟩⟩ sparse h valid active⟩


/-- In a minimal instance for rank r at threshold k, even the constraints
    on subfaces containing E alone forbid level k at any higher rank. -/
theorem rankDrop {p r s t : Nat} (d : Ground D) (q : FaceShadow.uniform D p L)
    (e : num D E = p) (cap : top L D s) (opt : FaceShadow.minimal D p E r s k L)
    (a : ∀ W, H W → sub E W ∧ L W ∧ num D W = s)
    (rel : relative D E i t H) (w : ∃ W, H W)
    (pr : p ≤ r) (ri : r < i) (is' : i ≤ s) (k2 : 2 ≤ k) {x : V} (u : E x) :
    t < k := by
  apply Classical.byContradiction
  intro n
  have enough (W) (h : H W) (X) (b : sub E X) (c : sub X W) (z : num D X ≤ i) :
      Many k (fun Y => H Y ∧ sub X Y) := by
    obtain ⟨Z,l,m,f⟩ := fill d c z ((a W h).2.2.symm ▸ is')
    exact BlockTools.weaken (Nat.le_of_not_lt n)
      (BlockTools.mono (fun _ v => ⟨v.1,comp l v.2⟩) (rel W h Z (comp b l) m f))
  have base : relative D E r k H := fun W h X b c z =>
    enough W h X b c (z.symm ▸ Nat.le_of_lt ri)
  obtain ⟨T,z,old,j,⟨W,h,c⟩,few⟩ :=
    FaceShadow.interface d q e cap opt a base w pr (by omega) k2 u
  have absent : ¬T x := by
    intro v
    apply old
    intro y g
    by_cases b : y = x
    · exact b.symm ▸ v
    exact j _ ⟨g,b⟩
  have b : sub E (put T x) := by
    intro y g
    by_cases l : y = x
    · exact .inr l
    exact .inl (j _ ⟨g,l⟩)
  have l : sub (put T x) W := fun _ g =>
    g.elim (c _) (fun t => t.symm ▸ (a _ h).1 _ u)
  apply few
  exact BlockTools.mono (fun _ v => ⟨v.1,fun _ m => v.2 _ (.inl m)⟩)
    (enough W h _ b l (by rw [plus d _ absent]; omega))

end FaceCopies
