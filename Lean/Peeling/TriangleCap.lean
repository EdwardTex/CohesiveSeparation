import TriangleBlock

namespace TriangleCap
open Cone SilentCore BlockTools TriangleBlock
variable {V : Type} {k K : Nat} {G H : Dig V} {S : V → Prop}

def star (G : Dig V) (S : V → Prop) : Dig (Option V)
  | none, none => False
  | none, some x | some x, none => S x
  | some x, some y => G x y

def marks (H : Dig V) : Dig (Option V)
  | some x, some y => H x y
  | _, _ => False

abbrev Mid (H : Dig V) (K : Nat) := TriangleBlock.Node (marks H) K
def outer (H : Dig V) (K : Nat) : Dig (Mid H K) :=
  glue (marks H) K (fun _ _ => False)
abbrev Point (H : Dig V) (K : Nat) := TriangleBlock.Node (outer H K) K
def net (H : Dig V) (K : Nat) (G : Dig V) (S : V → Prop) : Dig (Point H K) :=
  glue (outer H K) K (glue (marks H) K (star G S))
abbrev hub (H : Dig V) (K : Nat) : Point H K := .inl (.inl none)
abbrev port (H : Dig V) (K : Nat) (x : V) : Point H K := .inl (.inl (some x))
abbrev host (H : Dig V) (K : Nat) (G : Dig V) := net H K G (fun _ => True)

def Free (G : Dig V) := ∀ x y z, G x y → G x z → ¬ G y z

theorem starSym (s : Sym G) : Sym (star G S) := by
  rintro (_|x) (_|y) p
  · exact p
  · exact p
  · exact p
  · exact s _ _ p

theorem starSimple (ir : Simple G) : Simple (star G S) := by
  rintro (_|x)
  · exact id
  · exact ir x

theorem simpleNet (ir : Simple G) : Simple (net H K G S) :=
  simple (simple (starSimple ir))
theorem symNet (s : Sym G) : Sym (net H K G S) :=
  sym (sym (starSym s))

theorem neighbor (a : Point H K) :
    net H K G S (hub H K) a → ∃ x, a = port H K x ∧ S x := by
  rcases a with (_|⟨e,i⟩)|⟨e,i⟩
  · rename_i v
    cases v with
    | none => exact False.elim
    | some x => exact fun p => ⟨x,rfl,p⟩
  · rcases e with ⟨⟨x,y⟩,m,_⟩
    cases x <;> cases y <;> simp [marks] at m
    simp [net,hub,glue,side]
  · rcases e with ⟨⟨x,y⟩,m,_⟩
    rcases x with x|⟨p,j⟩ <;> rcases y with y|⟨q,l⟩
    · exact False.elim m
    · rcases q with ⟨⟨a,b⟩,t,_⟩
      cases a <;> cases b <;> simp [marks] at t
      simp [outer,glue,side] at m
      rcases m with rfl|rfl <;> simp [net,hub,glue,side]
    · rcases p with ⟨⟨a,b⟩,t,_⟩
      cases a <;> cases b <;> simp [marks] at t
      simp [outer,glue,side] at m
      rcases m with rfl|rfl <;> simp [net,hub,glue,side]
    · simp [net,hub,glue,side]

theorem liftCore (ir : Simple G) (s : Sym G) (inc : ∀ x y, G x y → H x y)
    (le : k ≤ K) (ok : ∀ x, S x → peel G k S x) :
    Feasible (host H K G) (net H K G S) k := by
  constructor
  · apply sub; apply sub
    rintro (_|x) (_|y) <;> simp [star]
  apply extend (simple (starSimple ir)) le (sym (starSym s))
  · exact sub (fun _ _ p => False.elim p)
  rintro (x|⟨e,i⟩) (y|⟨d,j⟩) p
  · right
    cases x <;> cases y
    · exact False.elim p
    · exact push (fun z => Sum.inl (some z)) (by simp)
        (fun _ u => u) (ok _ p).2
    · exact push (fun z => Sum.inl (some z)) (by simp)
        (fun _ u => u.symm) (ok _ p).2
    · rename_i x y
      exact weaken le (marked (P:=marks H) (x:=some x) (y:=some y) (inc x y p)
        (fun h => by cases Option.some.inj h; exact ir _ p))
  all_goals exact Or.inl p

theorem noStar {D : Dig (Option V)} (f : Free G) (gt : 1 < k)
    (h : Feasible (star G S) D k) : ∀ a b, ¬ D a b := by
  have no : ∀ x y, ¬D (some x) (some y) := by
    intro x y p
    apply Nat.not_le.mpr gt
    apply single none (h.2 _ _ p).2
    rintro (_|z) ⟨u,v⟩
    · rfl
    · exact (f x y z (h.1 _ _ p) (h.1 _ _ u) (h.1 _ _ v)).elim
  rintro (_|x) (_|y) p
  · exact h.1 _ _ p
  · have b := single none (h.2 _ _ p).2 (by
      rintro (_|z) m
      · rfl
      · exact (no _ _ m.2).elim)
    omega
  · have b := single none (h.2 _ _ p).2 (by
      rintro (_|z) m
      · rfl
      · exact (no _ _ m.1).elim)
    omega
  · exact no _ _ p

theorem upper (ir : Simple G) (s : Sym G) (f : Free G) (pos : 1 ≤ K)
    {a b : Point H K} (m : edgeAt (host H K G) k a b) : k ≤ K := by
  obtain ⟨D,p,l,h⟩ := m
  apply Nat.le_of_not_gt
  intro gt
  have feas : Feasible (host H K G) D k := ⟨l,h⟩
  obtain ⟨mid,old⟩ := strip (simple (starSimple ir)) (sym (starSym s)) gt feas
  obtain ⟨x,y,_,_,d⟩ := old _ _ p
  obtain ⟨base,plain⟩ := strip (starSimple ir) (starSym s) gt mid
  obtain ⟨u,v,_,_,e⟩ := plain _ _ d
  exact noStar f (Nat.lt_of_le_of_lt pos gt) base _ _ e

theorem project {D : Dig (Point H K)} (h : Feasible (host H K G) D k)
    (a b : Point H K) (p : D a b) :
    net H K G (coreAt G k) a b := by
  let U := fun x => D (hub H K) (port H K x) ∨ D (port H K x) (hub H K)
  have valid : ∀ x, U x → peel G k U x := by
    intro x q
    have m : Many k (fun z => D (hub H K) z ∧ D (port H K x) z) := by
      rcases q with u|u
      · exact (h.2 _ _ u).2
      · exact mono (fun _ t => t.symm) (h.2 _ _ u).2
    refine ⟨q,mapMany (fun z w => z = port H K w) ?_ ?_ m⟩
    · rintro z ⟨t,r⟩
      obtain ⟨y,rfl,_⟩ := neighbor z (h.1 _ _ t)
      exact ⟨y,⟨Or.inl t,h.1 _ _ r⟩,rfl⟩
    · exact fun _ _ _ l r => l.trans r.symm
  have w := h.1 _ _ p
  rcases a with ((_ | x)|_)|_ <;> rcases b with ((_ | y)|_)|_ <;> try exact w
  · exact ⟨U,Or.inl p,valid⟩
  · exact ⟨U,Or.inr p,valid⟩

theorem greatest (G : Dig V) (k : Nat) (x : V) (p : coreAt G k x) :
    peel G k (coreAt G k) x := by
  obtain ⟨S,q,h⟩ := p
  exact ⟨⟨S,q,h⟩,mono (fun _ t => ⟨⟨S,t.1,h⟩,t.2⟩) (h x q).2⟩

/-- The entire threshold relation, on every pair of physical vertices. -/
theorem labels (ir : Simple G) (s : Sym G) (f : Free G) (pos : 1 ≤ K)
    (inc : ∀ x y, G x y → H x y) (k : Nat) (a b : Point H K) :
    edgeAt (host H K G) k a b ↔ k ≤ K ∧ net H K G (coreAt G k) a b := by
  constructor
  · intro m
    have le := upper ir s f pos m
    obtain ⟨D,p,l,h⟩ := m
    exact ⟨le,project ⟨l,h⟩ a b p⟩
  · rintro ⟨le,m⟩
    have h := liftCore ir s inc le (greatest G k)
    exact ⟨_,m,h.1,h.2⟩

theorem edit (G F : Dig V) (H : Dig V) (K : Nat) (a b : Point H K) :
    (¬ (host H K G a b ↔ host H K F a b)) ↔
    ∃ x y, a = port H K x ∧ b = port H K y ∧ ¬ (G x y ↔ F x y) := by
  rcases a with ((_ | x)|⟨e,i⟩)|⟨d,j⟩ <;>
    rcases b with ((_ | y)|⟨u,l⟩)|⟨v,m⟩ <;>
    simp [host,net,port,glue,star]


theorem common {F : Dig V} {a b : Point H K} {S T : V → Prop}
    (l : host H K G a b) (r : host H K F a b) (eq : ∀ x, S x ↔ T x) :
    net H K G S a b ↔ net H K F T a b := by
  have e : S = T := funext fun x => propext (eq x)
  subst T
  rcases a with ((_ | x)|_)|_ <;> rcases b with ((_ | y)|_)|_ <;> first
    | exact Iff.rfl
    | exact ⟨fun _ => r,fun _ => l⟩

theorem twoLevels (h : ∀ x, Two G x) (k : Nat) (x : V) :
    coreAt G k x ↔ k ≤ 2 := by
  constructor
  · rintro ⟨S,p,q⟩
    apply Nat.le_of_not_gt
    intro gt
    exact (h x).2 ((coreThree G x).mp ⟨S,p,fun y a =>
      ⟨a,weaken (show 3 ≤ k from gt) (q _ a).2⟩⟩)
  · intro le
    refine ⟨fun _ => True,trivial,fun y _ => ⟨trivial,weaken le ?_⟩⟩
    obtain ⟨a,b,p,q,n⟩ := (h y).1
    refine ⟨fun i => if i = 0 then a else b,fun i => ?_,fun i j => ?_⟩
    · dsimp only; split <;> exact ⟨trivial,by assumption⟩
    · dsimp only
      split <;> split <;> simp [n,Ne.symm n] <;> omega

theorem graphFree (A : Dig V) : Free (graph A) := by
  intro x y z p q r
  have a := p.1
  have b := q.1
  have c := r.1
  cases ex : x.1 <;> cases ey : y.1 <;> cases ez : z.1 <;> simp_all

theorem graphLabels (A : Dig V) {H : Dig (Vertex V)}
    (inc : ∀ x y, graph A x y → H x y) (k : Nat) (a b : Point H 3) :
    edgeAt (host H 3 (graph A)) k a b ↔
      k ≤ 3 ∧ net H 3 (graph A) (coreAt (graph A) k) a b :=
  labels (fun _ m => m.1 rfl) (fun i j => (symm i j).mp)
    (graphFree A) (by decide) inc k a b

theorem frozen {A B : Dig V} {H : Dig (Vertex V)}
    (iA : ∀ x y, graph A x y → H x y) (iB : ∀ x y, graph B x y → H x y)
    (u : ∀ x, Two (graph A) x) (v : ∀ x, Two (graph B) x)
    (a b : Point H 3) (p : host H 3 (graph A) a b) (q : host H 3 (graph B) a b)
    (k : Nat) :
    edgeAt (host H 3 (graph A)) k a b ↔ edgeAt (host H 3 (graph B)) k a b := by
  rw [graphLabels A iA,graphLabels B iB]
  exact and_congr_right fun _ => common p q
    (fun x => (twoLevels u k x).trans (twoLevels v k x).symm)

/-- One fixed physical host, an arbitrary candidate envelope, and all old labels. -/
theorem backQuery {A : Dig V} {s t : V} {r : V → Nat} {N : Nat}
    {H : Dig (Vertex V)} (ord : Ordered A r) (bound : ∀ j, r j < N)
    (a : Thin A) (b : Thin (rev A)) (sink : ∀ j, ¬A t j) (src : ∀ j, ¬A j s)
    (inc : ∀ x y, graph (back A s t) x y → H x y) :
    (edgeAt (host H 3 (graph (back A s t))) 3 (hub H 3) (port H 3 (false,s,0))
      ↔ Path A s t) ∧
    (¬Path A s t → ∀ x y, host H 3 (graph A) x y → host H 3 (graph (back A s t)) x y →
      ∀ k, edgeAt (host H 3 (graph A)) k x y ↔
        edgeAt (host H 3 (graph (back A s t))) k x y) := by
  obtain ⟨init,test,no⟩ := SilentCore.query ord bound a b sink src
  constructor
  · rw [graphLabels _ inc]
    change (3 ≤ 3 ∧ coreAt _ 3 _) ↔ _
    rw [coreThree,test]
    simp
  · exact fun n => frozen (fun x y m => inc _ _ ((oneEdge x y).mpr (.inl m)))
      inc init (no n)

end TriangleCap
