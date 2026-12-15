import TriangleBlock
import TimeWire

/- A triangle transversal consists of vertices meeting every triangle.
   Use the actual undirected edge relation, including both orientations. -/
namespace HubTruss
open SilentCore Cone TriangleBlock BlockTools
variable {V : Type} {G D : Dig V} {x y a b : V}

abbrev live (G : Dig V) := edgeAt G 2

theorem two {P : V → Prop} {i j : V} (u : P i) (v : P j) (n : i ≠ j) : Many 2 P :=
  TimeWire.Stream.two u v n

theorem pair {P : V → Prop} (p : Many 2 P) : ∃ i j, P i ∧ P j ∧ i ≠ j := by
  obtain ⟨f,h,d⟩ := p
  exact ⟨_,_,h 0,h 1,fun e => (by decide : (0:Fin 2) ≠ 1) (d _ _ e)⟩

theorem both {P : V → Prop} (p : Many 2 P) (u : ∀ z, P z → z = a ∨ z = b) :
    P a ∧ P b := by
  obtain ⟨i,j,h,g,n⟩ := pair p
  rcases u i h with rfl|rfl <;> rcases u j g with e|e <;> grind

theorem present (p : live G x y) : G x y := by
  obtain ⟨_,m,h,_⟩ := p
  exact h _ _ m

theorem support (p : live G x y) :
    Many 2 (fun z => live G x z ∧ live G y z) := by
  obtain ⟨D,m,h,t⟩ := p
  exact mono (fun z q => ⟨⟨D,q.1,h,t⟩,⟨D,q.2,h,t⟩⟩) (t _ _ m).2

theorem flip (s : Sym G) (p : live G x y) : live G y x :=
  ⟨fun u v => live G u v ∨ live G v u,.inr p,
    fun _ _ q => q.elim present (fun r => s _ _ (present r)),by
      intro u v h
      refine ⟨h,?_⟩
      rcases h with t|t
      · exact mono (fun _ q => ⟨.inl q.1,.inl q.2⟩) (support t)
      exact mono (fun _ q => ⟨.inl q.2,.inl q.1⟩) (support t)⟩

def outside (a b x : V) := x ≠ a ∧ x ≠ b

structure Cover (G : Dig V) (a b : V) : Prop where
  sym : Sym G
  simple : Simple G
  distinct : a ≠ b
  hit : ∀ x y z, G x y → G x z → G y z → outside a b x → outside a b y →
    z = a ∨ z = b

variable (h : Cover G a b)
include h

theorem saturate (p : live G x y) (m : outside a b x) (n : outside a b y) :
    (live G x a ∧ live G y a) ∧ (live G x b ∧ live G y b) :=
  both (support p) (fun _ q => h.hit _ _ _ (present p) (present q.1) (present q.2) m n)

def common (G : Dig V) (a b x : V) := outside a b x ∧ G x a ∧ G x b
def base (G : Dig V) (a b : V) : Dig V :=
  fun x y => common G a b x ∧ common G a b y ∧ G x y

theorem spokeDown (no : ¬G a b) (m : outside a b x) (l : live G x a) :
    coreAt (base G a b) 2 x := by
  refine ⟨fun z => outside a b z ∧ live G z a,⟨m,l⟩,?_⟩
  rintro u ⟨n,p⟩
  refine ⟨⟨n,p⟩,mono ?_ (support p)⟩
  intro v q
  have w : outside a b v :=
    ⟨fun e => h.simple a (by subst v; exact present q.2),fun e => no (e ▸ present q.2)⟩
  obtain ⟨⟨c,d⟩,e,f⟩ := saturate h q.1 n w
  exact ⟨⟨w,d⟩,⟨n,present c,present e⟩,⟨w,present d,present f⟩,present q.1⟩

abbrev core (G : Dig V) (a b : V) := coreAt (base G a b) 2
omit h in
theorem coreInfo (u : core G a b x) : common G a b x ∧
    Many 2 (fun y => core G a b y ∧ G x y) := by
  obtain ⟨S,l,g⟩ := u
  obtain ⟨_,_,p,_,_⟩ := pair (g _ l).2
  exact ⟨p.2.1,mono (fun _ q => ⟨⟨S,q.1,g⟩,q.2.2.2⟩) (g _ l).2⟩

def inside (G : Dig V) (a b : V) (x y : V) :=
  (core G a b x ∧ core G a b y ∧ G x y) ∨
  (core G a b x ∧ (y = a ∨ y = b)) ∨ (core G a b y ∧ (x = a ∨ x = b))

theorem raise (p : inside G a b x y) : live G x y := by
  have edge {v w} (q : core G a b v) (r : w = a ∨ w = b) : G v w := by
    rcases r with rfl|rfl
    · exact (coreInfo q).1.2.1
    exact (coreInfo q).1.2.2
  refine ⟨inside G a b,p,?_,?_⟩
  · rintro u v (q|⟨q,r⟩|⟨q,r⟩)
    · exact q.2.2
    · exact edge q r
    exact h.sym _ _ (edge q r)
  intro u v q
  refine ⟨q,?_⟩
  rcases q with ⟨j,k,_⟩|⟨j,r⟩|⟨j,r⟩
  · exact two ⟨.inr (.inl ⟨j,.inl rfl⟩),.inr (.inl ⟨k,.inl rfl⟩)⟩
      ⟨.inr (.inl ⟨j,.inr rfl⟩),.inr (.inl ⟨k,.inr rfl⟩)⟩ h.distinct
  · exact mono (fun _ g => ⟨.inl ⟨j,g.1,g.2⟩,.inr (.inr ⟨g.1,r⟩)⟩) (coreInfo j).2
  exact mono (fun _ g => ⟨.inr (.inr ⟨g.1,r⟩),.inl ⟨j,g.1,g.2⟩⟩) (coreInfo j).2

theorem independent (no : ¬G a b) (m : outside a b x) (n : outside a b y) :
    (live G x y ↔ core G a b x ∧ core G a b y ∧ G x y) ∧
    (live G x a ↔ core G a b x) ∧ (live G x b ↔ core G a b x) := by
  refine ⟨⟨fun l => ?_,fun p => raise h (.inl p)⟩,
    ⟨spokeDown h no m,fun p => raise h (.inr (.inl ⟨p,.inl rfl⟩))⟩,
    ⟨fun l => ?_,fun p => raise h (.inr (.inl ⟨p,.inr rfl⟩))⟩⟩
  · have u := (saturate h l m n).1
    exact ⟨spokeDown h no m u.1,spokeDown h no n u.2,present l⟩
  obtain ⟨i,_,p,_,_⟩ := pair (support l)
  have f : outside a b i := ⟨fun e => no (h.sym _ _ (e ▸ present p.2)),
    fun e => h.simple b (by subst i; exact present p.2)⟩
  exact spokeDown h no m (saturate h p.1 m f).1.1

omit h in
theorem completeFour (s : Sym G) (d : Simple G) (p : G x y) (q : G x a) (r : G x b)
    (u : G y a) (v : G y b) (w : G a b) : live G x y := by
  let K := fun z => z = x ∨ z = y ∨ z = a ∨ z = b
  have good (i j : V) (l : K i) (m : K j) (n : i ≠ j) : G i j := by
    have := @s
    unfold Sym at this
    unfold K at *
    grind
  refine ⟨fun i j => K i ∧ K j ∧ i ≠ j,⟨.inl rfl,.inr (.inl rfl),
    fun e => d y (e ▸ p)⟩,fun _ _ t => good _ _ t.1 t.2.1 t.2.2,?_⟩
  intro i j t
  refine ⟨t,?_⟩
  have xy : x ≠ y := fun e => d y (e ▸ p)
  have xa : x ≠ a := fun e => d a (e ▸ q)
  have xb : x ≠ b := fun e => d b (e ▸ r)
  have ya : y ≠ a := fun e => d a (e ▸ u)
  have yb : y ≠ b := fun e => d b (e ▸ v)
  have ab : a ≠ b := fun e => d b (e ▸ w)
  have ex : ∃ z k, K z ∧ K k ∧ i ≠ z ∧ j ≠ z ∧ i ≠ k ∧ j ≠ k ∧ z ≠ k := by
    have fi := t.1
    have fj := t.2.1
    unfold K at *
    apply Classical.byContradiction
    intro no
    have tt : ∀ z k, K z → K k → i ≠ z → j ≠ z → i ≠ k → j ≠ k → z ≠ k → False :=
      fun z k f g l m n o e => no ⟨z,k,f,g,l,m,n,o,e⟩
    have a1 := tt x y
    have a2 := tt x a
    have a3 := tt x b
    have a4 := tt y a
    have a5 := tt y b
    have a6 := tt a b
    grind
  obtain ⟨z,k,f,g,l,m,n,o,e⟩ := ex
  exact two ⟨⟨t.1,f,l⟩,⟨t.2.1,f,m⟩⟩ ⟨⟨t.1,g,n⟩,⟨t.2.1,g,o⟩⟩ e

def quad (G : Dig V) (x y : V) :=
  G x y ∧ ∃ i j, G x i ∧ G x j ∧ G y i ∧ G y j ∧ G i j

omit h in
theorem turn (p : quad G x y) (s : Sym G) : quad G y x := by
  obtain ⟨e,i,j,u,v,w,z,m⟩ := p
  exact ⟨s _ _ e,i,j,w,z,u,v,m⟩

theorem neighbour (m : outside a b x) (t : y = a ∨ y = b) (p : live G x y) :
    ∃ z, outside a b z ∧ live G x z := by
  have g (i) (u : live G y i) : i ≠ y := by
    rintro rfl
    exact h.simple _ (present u)
  obtain ⟨i,j,u,v,e⟩ := pair (support p)
  have d := g _ u.2
  have f := g _ v.2
  by_cases n : outside a b i
  · exact ⟨_,n,u.1⟩
  exact ⟨j,by unfold outside at *; grind,v.1⟩

theorem joined (ab : G a b) : live G x y ↔ quad G x y := by
  have outer {u v} (l : live G u v) (m : outside a b u) : quad G u v := by
    by_cases o : outside a b v
    · obtain ⟨⟨c,d⟩,e,f⟩ := saturate h l m o
      exact ⟨present l,a,b,present c,present e,present d,present f,ab⟩
    have t : v = a ∨ v = b := by unfold outside at o; grind
    obtain ⟨z,n,r⟩ := neighbour h m t l
    obtain ⟨⟨c,d⟩,e,f⟩ := saturate h r m n
    rcases t with rfl|rfl
    · exact ⟨present l,z,b,present r,present e,h.sym _ _ (present d),ab,present f⟩
    exact ⟨present l,z,a,present r,present c,h.sym _ _ (present f),h.sym _ _ ab,present d⟩
  constructor
  · intro l
    by_cases m : outside a b x
    · exact outer l m
    by_cases n : outside a b y
    · exact turn (outer (flip h.sym l) n) h.sym
    obtain ⟨z,_,⟨i,j⟩,_⟩ := pair (support l)
    have d : x ≠ y := by rintro rfl; exact h.simple _ (present l)
    have f : x ≠ z := by rintro rfl; exact h.simple _ (present i)
    have g : y ≠ z := by rintro rfl; exact h.simple _ (present j)
    have o : outside a b z := by unfold outside at *; grind
    obtain ⟨w,r,q⟩ := neighbour h o (by unfold outside at m; grind) (flip h.sym i)
    obtain ⟨⟨_,u⟩,_,v⟩ := saturate h q o r
    have s (t) (k : ¬outside a b t) : G t w := by
      have e : t = a ∨ t = b := by unfold outside at k; grind
      rcases e with rfl|rfl
      · exact h.sym _ _ (present u)
      exact h.sym _ _ (present v)
    exact ⟨present l,z,w,present i,s x m,present j,s y n,present q⟩
  rintro ⟨p,_,_,q,r,u,v,w⟩
  exact completeFour h.sym h.simple p q r u v w
end HubTruss

namespace HubTruss
open SilentCore Cone BlockTools TriangleBlock
variable {V : Type} {G : Dig V}

/-- Each edge occurs in at most two triangles. -/
def thin (G : Dig V) :=
  ∀ x y, G x y → ¬Many 3 (fun z => G x z ∧ G y z)

/-- Include both orientations. Reachability is symmetric on actual edges. -/
def near (G : Dig V) (e f : V × V) :=
  f = (e.2,e.1) ∨ ∃ z, G e.1 z ∧ G e.2 z ∧ (f = (e.1,z) ∨ f = (e.2,z))

theorem forced (d : thin G) {x y z}
    (l : live G x y) (p : G x z) (q : G y z) : live G x z ∧ live G y z := by
  apply Classical.byContradiction
  intro n
  apply d x y (present l)
  apply mono _ (addOne z (support l) n)
  intro v t
  rcases t with rfl|t
  · exact ⟨p,q⟩
  exact ⟨present t.1,present t.2⟩

theorem component (s : Sym G) (d : thin G) (x y : V) :
    live G x y ↔ ∀ f, Path (near G) (x,y) f → tri 2 G f.1 f.2 := by
  constructor
  · intro l f path
    have u : live G f.1 f.2 := by
      induction path with
      | refl => exact l
      | step _ m ih =>
        rcases m with rfl|⟨z,p,q,rfl|rfl⟩
        · exact flip s ih
        · exact (forced d ih p q).1
        exact (forced d ih p q).2
    exact ⟨present u,mono (fun _ a => ⟨present a.1,present a.2⟩) (support u)⟩
  intro h
  refine ⟨fun a b => Path (near G) (x,y) (a,b),.refl,fun _ _ p => (h _ p).1,?_⟩
  intro a b p
  refine ⟨p,mono ?_ (h _ p).2⟩
  exact fun z u => ⟨p.step (.inr ⟨z,u.1,u.2,.inl rfl⟩),
    p.step (.inr ⟨z,u.1,u.2,.inr rfl⟩)⟩
end HubTruss

namespace HubTruss
open SilentCore Cone BlockTools
variable {V : Type} {G : Dig V} {k : Nat}

/-- A nonempty support-k layer forces k distinct vertices in every
    triangle transversal. This needs only coverage on the selected edges. -/
theorem width {H : V → Prop} {x y : V}
    (cover : ∀ a b c, G a b → G a c → G b c → H a ∨ H b ∨ H c)
    (m : edgeAt G k x y) : Many k H := by
  obtain ⟨D,l,s,t⟩ := m
  apply Classical.byContradiction
  intro n
  have outside (i j : V) (q : D i j) : ∃ z, D i z ∧ D j z ∧ ¬H z := by
    apply Classical.byContradiction
    intro no
    exact n (mono (fun z u => Classical.byContradiction fun h => no ⟨z,u.1,u.2,h⟩)
      (t i j q).2)
  obtain ⟨a,ax,_,ea⟩ := outside x y l
  obtain ⟨b,_,ab,eb⟩ := outside x a ax
  obtain ⟨c,ac,bc,ec⟩ := outside a b ab
  exact (cover _ _ _ (s _ _ ab) (s _ _ ac) (s _ _ bc)).elim ea (fun u => u.elim eb ec)
end HubTruss
