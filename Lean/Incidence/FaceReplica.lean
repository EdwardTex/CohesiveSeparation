import FaceCopies

/- Realization by ordinary p-records, without assuming parts.
   An auxiliary point is used instead of, never together with,
   the original point at its site. -/
namespace FaceReplica
open DeltaFamily FaceCount FaceCopies FaceShadow Mass
open scoped Classical
variable {V J : Type} {D : List V} {M : List (V ⊕ J)} {f : J → V}
  {E X W T : SetOf V} {A B : SetOf (V ⊕ J)} {P : Family V}
  {a b : Option J} {i p : Nat}

noncomputable def point (f : J → V) : Option J → V → V ⊕ J
  | none, x => .inl x
  | some j, x => if x = f j then .inr j else .inl x

def back (f : J → V) : V ⊕ J → V
  | .inl x => x
  | .inr j => f j

theorem inverse (f : J → V) (a : Option J) (x : V) : back f (point f a x) = x := by
  cases a with
  | none => rfl
  | some j => simp only [point]; split <;> simp_all [back]

def copy (f : J → V) (a : Option J) (W : SetOf V) : SetOf (V ⊕ J) :=
  fun y => ∃ x, W x ∧ point f a x = y

theorem mono (s : sub X W) : sub (copy f a X) (copy f a W) := by
  rintro _ ⟨x,g,rfl⟩
  exact ⟨x,s x g,rfl⟩

theorem decode (s : sub (copy f a X) (copy f b W)) : sub X W := by
  intro x t
  obtain ⟨y,m,e⟩ := s _ ⟨x,t,rfl⟩
  have q := congrArg (back f) e
  rw [inverse,inverse] at q
  exact q ▸ m

theorem occurs {j : J} : copy f a X (.inr j) ↔ a = some j ∧ X (f j) := by
  constructor
  · rintro ⟨x,t,e⟩
    cases a with
    | none => cases e
    | some l =>
      simp only [point] at e
      split at e
      · cases e; subst x; exact ⟨rfl,t⟩
      contradiction
  rintro ⟨rfl,g⟩
  exact ⟨_,g,by simp [point]⟩

theorem main {j : J} : ¬copy f (some j) X (.inl (f j)) := by
  rintro ⟨u,_,e⟩
  simp only [point] at e
  split at e
  · contradiction
  cases e; contradiction

theorem recover (s : sub A (copy f a W)) :
    ∃ X, sub X W ∧ A = copy f a X := by
  let Z := fun x => W x ∧ A (point f a x)
  refine ⟨Z,fun _ t => t.1,antisym ?_ ?_⟩
  · intro y m
    obtain ⟨x,t,rfl⟩ := s _ m
    exact ⟨x,⟨t,m⟩,rfl⟩
  rintro _ ⟨_,t,rfl⟩
  exact t.2

theorem card {X : SetOf V} (d : Ground D) (m : Ground M) :
    num M (copy f a X) = num D X := by
  by_cases h : ∃ x, X x
  · obtain ⟨x,n⟩ := h
    have eq : copy f a (drop X x) = drop (copy f a X) (point f a x) := by
      apply antisym
      · rintro _ ⟨y,t,rfl⟩
        refine ⟨⟨y,t.1,rfl⟩,fun b => t.2 ?_⟩
        simpa only [inverse] using congrArg (back f) b
      rintro _ ⟨⟨y,t,rfl⟩,g⟩
      exact ⟨y,⟨t,fun b => g (b ▸ rfl)⟩,rfl⟩
    have u : num D (drop X x)+1 = num D X := FrozenBound.minus d.nd _ _ (d.all _) n
    have v : num M (drop (copy f a X) (point f a x))+1 = num M (copy f a X) :=
      FrozenBound.minus m.nd _ _ (m.all _) ⟨x,n,rfl⟩
    rw [←eq,card (X:=drop X x) d m] at v
    exact v.symm.trans u
  have z (x) : ¬X x := fun t => h ⟨x,t⟩
  have zero {U : Type} (B : List U) : B.filter (fun _ => false) = [] := by
    induction B <;> simp_all
  simp [num,MoonBound.inside,copy,z,zero]
termination_by num D X
decreasing_by omega

/-- Each record is supplied by one physical copy of an original face. -/
def host (M : List (V ⊕ J)) (p : Nat) (f : J → V) (P : Family V) : Family (V ⊕ J) :=
  fun A => ∀ Y, num M Y = p → sub Y A → ∃ a W, P W ∧ sub Y (copy f a W)

theorem uniformHost : uniform M p (host M p f P) :=
  fun _ => ⟨fun h _ _ t _ n u => h _ n (comp u t),fun h Y n s => h Y n s Y n (reflSub _)⟩

theorem extend (g : P W) : host M p f P (copy f a W) :=
  fun _ _ t => ⟨_,_,g,t⟩

theorem pair (m : Ground M) (p2 : 2 ≤ p) (n : p ≤ num M A) (g : host M p f P A)
    {x y} (u : A x) (v : A y) : ∃ a W, copy f a W x ∧ copy f a W y := by
  let Z := fun z => z = x ∨ z = y
  have z : num M Z ≤ 2 := Nat.le_trans
    (Mass.union M (Q:=fun z => z=x) (R:=fun z => z=y) (fun _ _ t => t))
    (Nat.add_le_add (Mass.solo m.nd (x:=x) (fun _ _ t => t))
      (Mass.solo m.nd (x:=y) (fun _ _ t => t)))
  have j : sub Z A := by rintro _ (rfl|rfl) <;> assumption
  obtain ⟨T,b,c,l⟩ := fill m j (Nat.le_trans z p2) n
  obtain ⟨a,W,_,h⟩ := g T l c
  exact ⟨a,W,h _ (b _ (.inl rfl)),h _ (b _ (.inr rfl))⟩

theorem classify (d : Ground D) (m : Ground M) (p2 : 2 ≤ p)
    (h : uniform D p P) (n : p ≤ num M A) (g : host M p f P A) :
    ∃ a W, P W ∧ A = copy f a W := by
  have cover : ∃ a, sub A (copy f a (fun _ => True)) := by
    by_cases q : ∃ j, A (.inr j)
    · obtain ⟨j,v⟩ := q
      refine ⟨some j,fun y t => ?_⟩
      obtain ⟨a,W,z,b⟩ := pair m p2 n g v t
      have := (occurs.mp z).1
      subst a
      exact mono (fun _ _ => trivial) _ b
    refine ⟨none,?_⟩
    rintro (x|j) t
    · exact ⟨x,trivial,rfl⟩
    exact (q ⟨j,t⟩).elim
  obtain ⟨a,v⟩ := cover
  obtain ⟨W,_,rfl⟩ := recover v
  refine ⟨a,W,(h _).mpr ?_,rfl⟩
  intro X l t
  obtain ⟨b,U,s,j⟩ := g (copy f a X) ((card d m).trans l) (mono t)
  exact her h _ _ (decode j) s

theorem onlyOriginal (site : ∀ j, E (f j)) (e : sub (copy f none E) (copy f a W)) :
    a = none := by
  cases a with
  | none => rfl
  | some j => exact (main (j:=j) (e (.inl (f j)) ⟨_,site j,rfl⟩)).elim

theorem births (d : Ground D) (m : Ground M) (p2 : 2 ≤ p) (h : uniform D p P)
    (site : ∀ j, E (f j)) (edit : num D E = p) :
    birth (host M p f P) (copy f none E) A ↔ ∃ W, birth P E W ∧ A = copy f none W := by
  have size {B} (e : sub (copy f none E) B) : p ≤ num M B :=
    (show num M (copy f none E) = p from (card d m).trans edit) ▸
      Mass.mono M (P:=copy f none E) (Q:=B) (fun _ _ => e _)
  rw [birthIff]
  constructor
  · rintro ⟨g,t⟩
    obtain ⟨a,W,b,rfl⟩ := classify d m p2 h (size t) g.1
    have := onlyOriginal site t
    subst a
    refine ⟨W,birthIff.mpr ⟨⟨b,?_⟩,decode t⟩,rfl⟩
    exact fun Z u i => decode (g.2 _ (extend u) (mono i))
  rintro ⟨W,l,rfl⟩
  obtain ⟨g,t⟩ := birthIff.mp l
  refine ⟨⟨extend g.1,?_⟩,mono t⟩
  intro B b c
  have n := comp (mono t) c
  obtain ⟨a,Z,j,rfl⟩ := classify d m p2 h (size n) b
  have := onlyOriginal site n
  subst a
  exact mono (g.2 _ j (decode c))

theorem lossless (d : Ground D) (m : Ground M) (p2 : 2 ≤ p) (h : uniform D p P)
    (site : ∀ j, E (f j)) (cover : ∀ z, E z → ∃ j, f j = z)
    (edit : num D E = p) : ¬loss (host M p f P) (copy f none E) A := by
  intro l
  obtain ⟨a,W,x,b,t,rfl⟩ := (lossIff (her uniformHost)).mp l
  obtain ⟨Z,g,rfl⟩ := (births d m p2 h site edit).mp b
  obtain ⟨z,u,rfl⟩ := t
  obtain ⟨j,q⟩ := cover z u
  subst z
  have c := birthIff.mp g
  have subface : sub (drop (copy f none Z) (point f none (f j))) (copy f (some j) Z) := by
    rintro _ ⟨⟨y,t,rfl⟩,e⟩
    have ne : y ≠ f j := fun v => e (v ▸ rfl)
    exact ⟨_,t,by simp [point,ne]⟩
  have w := a.2 _ ⟨extend c.1.1,fun t => by cases onlyOriginal site t⟩ subface
  obtain ⟨b,_,l⟩ := w _ (occurs.mpr ⟨rfl,c.2 _ u⟩) |>.1
  cases l

theorem canonical (a : Option J) (X : SetOf V) :
    copy f (tag f a X) X = copy f a X := by
  cases a with
  | none => rfl
  | some j =>
    by_cases q : X (f j)
    · simp [tag,q]
    simp only [tag,if_neg q]
    have t (x) (u : X x) : point f (some j) x = point f none x := by
      simp [point,show x ≠ f j from fun e => q (e ▸ u)]
    apply antisym
    · rintro _ ⟨x,u,rfl⟩; exact ⟨x,u,t x u⟩
    rintro _ ⟨x,u,rfl⟩; exact ⟨x,u,(t x u).symm⟩

theorem uniqueTag (t : tag f a X = a) (e : copy f a X = copy f b X) :
    tag f b X = a := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have n : ¬X (f j) := fun u =>
        main (j:=j) (X:=X) (e ▸ (show copy f none X (.inl (f j)) from ⟨_,u,rfl⟩))
      simp [tag,n]
  | some j =>
    have u := (privateIff.mp t).2
    have g : copy f b X (.inr j) := e ▸ occurs.mpr ⟨rfl,u⟩
    exact privateIff.mpr (occurs.mp g)

theorem incidence (d : Ground D) (m : Ground M) (t : tag f a X = a) :
    joins D f i (a,X) (b,W) ↔ num M (copy f a X) = i ∧ sub (copy f a X) (copy f b W) := by
  rw [card d m]
  constructor
  · rintro ⟨n,j,l⟩
    change tag f b X = a at l
    exact ⟨n,by rw [←l,canonical]; exact mono j⟩
  rintro ⟨n,g⟩
  refine ⟨n,decode g,?_⟩
  obtain ⟨Y,_,e⟩ := recover g
  have eq := antisym (decode (show sub (copy f a X) (copy f b Y) from e ▸ reflSub _))
    (decode (show sub (copy f b Y) (copy f a X) from e ▸ reflSub _))
  subst Y
  exact uniqueTag t e


open FaceBarrier Cone Incidence
variable {s k : Nat} {on : Prop} {u v : Node V J}

def snap (M : List (V ⊕ J)) (p : Nat) (f : J → V) (P : Family V)
    (E : SetOf V) (on : Prop) : Family (V ⊕ J) :=
  fun A => host M p f P A ∧ (sub (copy f none E) A → on)

def family (D : List V) (P : Family V) (s : Nat) : Family V :=
  fun W => P W ∧ num D W = s

noncomputable def physical (f : J → V) (u : Node V J) := copy f u.1 u.2

theorem stable (h : joins D f i u v) : tag f u.1 u.2 = u.1 := by
  rcases u with ⟨_|j,X⟩
  · rfl
  exact privateIff.mpr ⟨rfl,(privateIff.mp h.2.2).2⟩

theorem inject (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    (a : space (family D P s) on u) (b : space (family D P s) on v)
    (e : physical f u = physical f v) : u = v := by
  have t (w : Node V J) (m : family D P s w.2) : tag f w.1 w.2 = w.1 := by
    rcases w with ⟨_|j,X⟩
    · rfl
    exact privateIff.mpr ⟨rfl,full _ m _ (site j)⟩
  have x := t _ a.1
  have y := t _ b.1
  have j : u.2 = v.2 := antisym (decode (show sub (physical f u) (physical f v) by rw [e]; exact reflSub _))
    (decode (show sub (physical f v) (physical f u) by rw [e]; exact reflSub _))
  unfold physical at e
  rw [j] at e x
  exact Prod.ext ((uniqueTag x e).symm.trans y) j

theorem identify (d : Ground D) (m : Ground M)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    (l : family D P s v.2) :
    space (family D P s) on v ↔
      snap M p f P E on (physical f v) ∧ num M (physical f v) = s := by
  refine ⟨fun t => ⟨⟨extend l.1,fun h => t.2.resolve_left
    (fun ne => ne (onlyOriginal site h))⟩,(card d m).trans l.2⟩,?_⟩
  rintro ⟨⟨_,g⟩,_⟩
  refine ⟨l,Classical.or_iff_not_imp_left.mpr ?_⟩
  intro h
  have z := Classical.byContradiction h
  apply g
  unfold physical
  rw [z]
  exact mono (full _ l)

theorem read (d : Ground D) (m : Ground M) (p2 : 2 ≤ p) (ps : p ≤ s) (h : uniform D p P)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    (z : snap M p f P E on A) (n : num M A = s) :
    ∃ w : Node V J, space (family D P s) on w ∧ physical f w = A := by
  obtain ⟨a,W,t,rfl⟩ := classify d m p2 h (n.symm ▸ ps) z.1
  have b : family D P s W := ⟨t,(card d m).symm.trans n⟩
  exact ⟨(a,W),(identify d m site full b).mpr ⟨z,n⟩,rfl⟩

theorem unpack (d : Ground D) (m : Ground M) (p2 : 2 ≤ p) (ps : p ≤ s) (h : uniform D p P)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y) :
    closed D f i k (fun w => space (family D P s) on w ∧
      active (snap M p f P E on) M i s k (physical f w)) := by
  rintro w ⟨_,l⟩ x j
  have g := (incidence d m (stable j)).mp j
  have u := FaceBranch.extensions (l.2.2 _ g.1 g.2)
  apply Cone.mapMany (fun A y => physical f y = A) _ _ u
  · rintro A ⟨t,b⟩
    obtain ⟨y,z,rfl⟩ := read d m p2 ps h site full b.1 b.2.1
    exact ⟨y,⟨⟨z,b⟩,(incidence d m (stable j)).mpr ⟨g.1,t⟩⟩,rfl⟩
  exact fun _ _ _ a b => a.symm.trans b

theorem pack (d : Ground D) (m : Ground M)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    {R : SetOf (Node V J)} (c : closed D f i k R)
    (valid : sub R (space (family D P s) on)) (g : R v) :
    active (snap M p f P E on) M i s k (physical f v) := by
  have top (w) (u : R w) := (identify (p:=p) d m site full (valid w u).1).mp (valid w u)
  let S := fun A => num M A = i ∧ ∃ w, R w ∧ sub A (physical f w)
  have ok : good (faces (snap M p f P E on) M i s) k S := by
    rintro A ⟨n,w,u,l⟩
    have b := top _ u
    refine ⟨⟨⟨her uniformHost _ _ l b.1.1,fun e => b.1.2 (comp e l)⟩,n⟩,?_⟩
    obtain ⟨X,t,e⟩ := recover l
    have sz : num D X = i := by rw [e,card d m] at n; exact n
    let x : Node V J := (tag f w.1 X,X)
    have j : joins D f i x w := ⟨sz,t,rfl⟩
    have eq : physical f x = A := (canonical w.1 X).trans e.symm
    obtain ⟨p,a,r⟩ := c w u x j
    refine ⟨fun b => physical f (p b),?_,fun b q y =>
      r _ _ (inject site full (valid _ (a b).1) (valid _ (a q).1) y)⟩
    intro b
    have z : sub (physical f x) (physical f (p b)) :=
      ((incidence d m (stable j)).mp (a b).2).2
    rw [eq] at z
    exact ⟨top _ (a b).1,⟨n,z⟩,fun _ o => ⟨o.1,_,(a b).1,o.2⟩⟩
  exact ⟨(top _ g).1,(top _ g).2,fun _ n l => ⟨S,ok,n,_,g,l⟩⟩

/-- An active new top face has an active pre-edit realization
    at every replacement point. -/
theorem replay (d : Ground D) (m : Ground M) (p2 : 2 ≤ p) (ps : p ≤ s) (h : uniform D p P)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    (has : ∃ z, E z)
    (slots : Many k (fun _ : J => True) ∨ ¬∃ H, sub H (family D P s) ∧
      (∃ W, H W) ∧ FaceBranch.relative D E i k H)
    (g : active (host M p f P) M i s k A) (e : sub (copy f none E) A) (j : J) :
    ∃ W, A = copy f none W ∧
      active (old (host M p f P) (copy f none E)) M i s k (copy f (some j) W) := by
  obtain ⟨a,W,t,rfl⟩ := classify d m p2 h (g.2.1.symm ▸ ps) g.1
  have z := onlyOriginal site e
  subst a
  have l : family D P s W := ⟨t,(card d m).symm.trans g.2.1⟩
  let R := fun w : Node V J => space (family D P s) True w ∧
    active (snap M p f P E True) M i s k (physical f w)
  have c : closed D f i k R := unpack d m p2 ps h site full
  have v : sub R (space (family D P s) True) := fun _ a => a.1
  have eq : host M p f P = snap M p f P E True := by
    funext U
    exact propext ⟨fun a => ⟨a,fun _ => trivial⟩,fun a => a.1⟩
  rw [eq] at g
  have w : shapes R W := ⟨none,⟨l,.inr trivial⟩,g⟩
  have subL : sub (shapes R) (family D P s) := by
    rintro _ ⟨_,b⟩
    exact b.1.1
  have y := compress d site full c v
  obtain ⟨x,lx⟩ := has
  have n := slots.resolve_right (fun no => no ⟨_,subL,⟨_,w⟩,
    fun _ a _ b t n => (y _ a _ n t).1 ⟨x,lx,b _ lx⟩⟩)
  have b := enough n y
  refine ⟨W,rfl,?_⟩
  exact pack (on:=False) (v:=(some j,W)) d m site full (expand site b)
    (fun _ z => ⟨subL _ z.1,z.2⟩) ⟨w,.inl (by simp)⟩

/-- Simultaneous protection for all positive object ranks on the isolated site.
    Old faces need not have any incident witness in the pre-edit graph. -/
theorem freeze (d : Ground D) (m : Ground M) (p2 : 2 ≤ p) (ps : p ≤ s) (h : uniform D p P)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    (has : ∃ z, E z)
    (cover : ∀ z, E z → ∃ j, f j = z)
    (slots : Many k (fun _ : J => True) ∨ ¬∃ H, sub H (family D P s) ∧
      (∃ W, H W) ∧ FaceBranch.relative D E i k H) :
    ¬FaceBranch.gain (host M p f P) M (copy f none E) i s k := by
  intro gain
  obtain ⟨X,A,o,dead,new,u⟩ := (boundary (extension (her uniformHost))).mp gain
  have e : sub (copy f none E) A :=
    Classical.byContradiction fun n => new ⟨⟨u.1.1,n⟩,u.1.2⟩
  have a : active (host M p f P) M i s k A :=
    ⟨u.1.1,u.1.2,fun _ i j => u.2.2 _ ⟨i,j⟩⟩
  have miss : ∃ z, E z ∧ ¬ X (.inl z) := by
    apply Classical.byContradiction
    intro n
    apply o.1.2
    rintro _ ⟨z,b,rfl⟩
    exact Classical.byContradiction fun r => n ⟨z,b,r⟩
  obtain ⟨z,b,t⟩ := miss
  obtain ⟨j,rfl⟩ := cover z b
  obtain ⟨W,l,g⟩ := replay d m p2 ps h site full has slots a e j
  apply dead
  apply g.2.2 _ u.2.1.1
  have s' := u.2.1.2
  rw [l] at s'
  intro x xx
  obtain ⟨y,a,rfl⟩ := s' _ xx
  have ne : y ≠ f j := fun v => t (v ▸ xx)
  exact ⟨_,a,by simp [point,ne]⟩

/-- One common supply of k-1 replacements (also covering E) protects
    every strictly larger rank and every threshold t at a minimal site. -/
theorem freezeOptimal {r t : Nat} (d : Ground D) (m : Ground M) (p2 : 2 ≤ p)
    (h : uniform D p P) (e : num D E = p) (cap : FaceBranch.top P D s)
    (opt : minimal D p E r s k P) (pr : p ≤ r) (ri : r < i) (is' : i ≤ s) (k2 : 2 ≤ k)
    (site : ∀ j, E (f j)) (full : ∀ Y, family D P s Y → sub E Y)
    (cover : ∀ z, E z → ∃ j, f j = z) (slots : Many (k-1) (fun _ : J => True)) :
    ¬FaceBranch.gain (host M p f P) M (copy f none E) i s t := by
  obtain ⟨a,g,inj⟩ := slots
  have j := a ⟨0,by omega⟩
  refine freeze d m p2 (by omega) h site full ⟨_,site j⟩ cover ?_
  by_cases b : t < k
  · exact .inl (BlockTools.weaken (show t ≤ k-1 by omega) ⟨a,g,inj⟩)
  right
  rintro ⟨H,u,w,v⟩
  exact b (rankDrop d h e cap opt (fun Y y => ⟨full _ (u _ y),u _ y⟩)
    v w pr ri is' k2 (site j))

end FaceReplica
