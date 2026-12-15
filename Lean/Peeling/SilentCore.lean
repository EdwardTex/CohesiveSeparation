import Std

/- A single back arc turns a reachability query into a 3-core query.
   No decidability, finiteness or linear order on vertex names is needed. -/
namespace SilentCore
variable {V : Type}
abbrev Dig (V : Type) := V → V → Prop
def rev (A : Dig V) : Dig V := fun i j => A j i
def Three (P : V → Prop) :=
  ∃ a b c, P a ∧ P b ∧ P c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
def Thin (A : Dig V) := ∀ i, ¬Three (A i)
def Closed (A : Dig V) (U : V → Prop) :=
  ∀ i, U i → (∃ j, U j ∧ A i j) ∧ (∃ j, U j ∧ A j i)
def Active (A : Dig V) (i : V) := ∃ U, U i ∧ Closed A U

abbrev Side (V : Type) := V × Fin 3
def row (A : Dig V) (x y : Side V) :=
  (x.1 = y.1 ∧ (x.2 ≠ 0 ∨ y.2 ≠ 0)) ∨ (x.2 = 0 ∧ y.2 = 0 ∧ A x.1 y.1)
def Good (A : Dig V) (L R : Side V → Prop) :=
  ∀ x, L x → Three (fun y => R y ∧ row A x y)
def Bi (A : Dig V) (L R : Side V → Prop) := Good A L R ∧ Good (rev A) R L
variable {A : Dig V} {L R : Side V → Prop} {i : V} {k : Fin 3}

theorem inside (thin : Thin A) (ok : Good A L R) (h : L (i,k)) :
    ∃ l, l ≠ 0 ∧ R (i,l) := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,⟨p,u⟩,⟨q,v⟩,⟨r,w⟩,ab,ac,bc⟩ := ok _ h
  apply Classical.byContradiction
  intro no
  have zero : ∀ j l, R (j,l) → row A (i,k) (j,l) → l = 0 ∧ (i = j ∨ A i j) := by
    rintro j l m (⟨e,_⟩|⟨_,e,g⟩)
    · change i = j at e
      subst j
      exact ⟨Classical.byContradiction fun ne => no ⟨l,ne,m⟩,Or.inl rfl⟩
    · exact ⟨e,Or.inr g⟩
  obtain ⟨rfl,_⟩ := zero x a p u
  obtain ⟨rfl,_⟩ := zero y b q v
  obtain ⟨rfl,_⟩ := zero z c r w
  apply thin i
  refine ⟨x,y,z,?_,?_,?_,?_,?_,?_⟩ <;> simp [row] at * <;> grind

theorem force (ok : Good A L R) (h : L (i,k)) (nz : k ≠ 0) (l : Fin 3) :
    R (i,l) := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,⟨p,u⟩,⟨q,v⟩,⟨r,w⟩,ab,ac,bc⟩ := ok _ h
  simp [row,nz] at u v w
  subst x y z
  simp at ab ac bc
  rcases (show l = a ∨ l = b ∨ l = c by omega) with e|e|e <;> subst l <;> assumption

theorem external (ok : Good A L R) (h : L (i,0)) : ∃ j, R (j,0) ∧ A i j := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,⟨p,u⟩,⟨q,v⟩,⟨r,w⟩,ab,ac,bc⟩ := ok _ h
  apply Classical.byContradiction
  intro no
  have aux : ∀ j l, R (j,l) → row A (i,0) (j,l) → i = j ∧ l ≠ 0 := by
    intro j l m adj
    simp [row] at adj
    grind
  obtain ⟨rfl,na⟩ := aux x a p u
  obtain ⟨rfl,nb⟩ := aux y b q v
  obtain ⟨rfl,nc⟩ := aux z c r w
  simp at ab ac bc
  omega

theorem block (thin : Thin A) (ok : Bi A L R) (h : L (i,k)) :
    (∀ l, L (i,l)) ∧ (∀ l, R (i,l)) := by
  obtain ⟨l,nz,p⟩ := inside thin ok.1 h
  have all := force ok.2 p nz
  exact ⟨all,force ok.1 (all 1) (by decide)⟩

theorem project (a : Thin A) (b : Thin (rev A)) (ok : Bi A L R) :
    Closed A (fun j => L (j,0)) := by
  intro j m
  have p := (block a ok m).2 0
  obtain ⟨x,r,ax⟩ := external ok.1 m
  exact ⟨⟨x,(block b (L:=R) (R:=L) ⟨ok.2,ok.1⟩ r).2 0,ax⟩,external ok.2 p⟩

theorem expand {U : V → Prop} (h : ∀ i, U i → ∃ j, U j ∧ A i j) :
    Good A (fun x => U x.1) (fun x => U x.1) := by
  rintro ⟨i,k⟩ m
  obtain ⟨j,n,e⟩ := h i m
  by_cases z : k = 0
  · refine ⟨(i,1),(i,2),(j,0),?_,?_,?_,?_,?_,?_⟩ <;> simp [row,z,e,n,show U i from m]
  · refine ⟨(i,1),(i,2),(i,0),?_,?_,?_,?_,?_,?_⟩ <;> simp [row,z,show U i from m]

abbrev Vertex (V : Type) := Bool × Side V
def graph (A : Dig V) : Dig (Vertex V) := fun x y =>
  x.1 ≠ y.1 ∧ (if x.1 then row (rev A) x.2 y.2 else row A x.2 y.2)
def Core (G : Dig V) (x : V) :=
  ∃ U : V → Prop, U x ∧ ∀ v, U v → Three (fun u => U u ∧ G v u)
def Two (G : Dig V) (x : V) :=
  (∃ a b, G x a ∧ G x b ∧ a ≠ b) ∧ ¬Core G x

theorem symm (x y : Vertex V) : graph A x y ↔ graph A y x := by
  rcases x with ⟨_|_,i,k⟩ <;> rcases y with ⟨_|_,j,l⟩ <;>
    simp [graph,row,rev] <;> grind

theorem base (x : Vertex V) : ∃ a b, graph A x a ∧ graph A x b ∧ a ≠ b := by
  rcases x with ⟨b,i,k⟩
  refine ⟨(!b,i,1),(!b,i,2),?_⟩
  cases b <;> simp [graph,row]

theorem row_equiv (U : Vertex V → Prop) (b : Bool) (x : Side V) :
    Three (fun y => U y ∧ graph A (b,x) y) ↔
    Three (fun y => U (!b,y) ∧ row (if b then rev A else A) x y) := by
  constructor
  · rintro ⟨⟨d,u⟩,⟨e,v⟩,⟨f,w⟩,⟨p,h⟩,⟨q,j⟩,⟨r,g⟩,a,c,l⟩
    have aux : ∀ m : Bool, b ≠ m → (!b) = m := by intro m; cases m <;> cases b <;> decide
    have hd := aux d h.1
    have he := aux e j.1
    have hf := aux f g.1
    subst d e f
    refine ⟨u,v,w,⟨p,?_⟩,⟨q,?_⟩,⟨r,?_⟩,?_,?_,?_⟩
    · cases b <;> exact h.2
    · cases b <;> exact j.2
    · cases b <;> exact g.2
    all_goals simp_all
  · rintro ⟨u,v,w,⟨p,h⟩,⟨q,j⟩,⟨r,g⟩,a,c,l⟩
    refine ⟨(!b,u),(!b,v),(!b,w),⟨p,?_⟩,⟨q,?_⟩,⟨r,?_⟩,?_,?_,?_⟩ <;>
      cases b <;> simp_all [graph]

theorem transfer (a : Thin A) (b : Thin (rev A)) (x : Vertex V) :
    Core (graph A) x ↔ Active A x.2.1 := by
  constructor
  · rintro ⟨U,p,h⟩
    have good : Bi A (fun z => U (false,z)) (fun z => U (true,z)) :=
      ⟨fun z m => (row_equiv U false z).mp (h _ m),fun z m => (row_equiv U true z).mp (h _ m)⟩
    refine ⟨_,?_,project a b good⟩
    rcases x with ⟨_|_,j,l⟩
    · exact (block a good p).1 0
    · exact (block b (L:=fun z => U (true,z)) (R:=fun z => U (false,z))
        ⟨good.2,good.1⟩ p).2 0
  · rintro ⟨U,p,h⟩
    refine ⟨fun z => U z.2.1,p,?_⟩
    rintro ⟨d,z⟩ m
    apply (row_equiv _ d z).mpr
    cases d
    · exact expand (A:=A) (U:=U) (fun j n => (h j n).1) z m
    · exact expand (A:=rev A) (U:=U) (fun j n => (h j n).2) z m

inductive Path (A : Dig V) (s : V) : V → Prop
  | refl : Path A s s
  | step {i j} : Path A s i → A i j → Path A s j

variable {s t : V}
def back (A : Dig V) (s t : V) : Dig V := fun i j => A i j ∨ (i = t ∧ j = s)
def Ordered (A : Dig V) (r : V → Nat) := ∀ i j, A i j → r i < r j

theorem acyclic {r : V → Nat} (ord : Ordered A r) : ∀ i, ¬Active A i := by
  rintro j ⟨U,m,h⟩
  induction j using (measure r).wf.induction with
  | h j ih =>
    obtain ⟨x,p,e⟩ := (h j m).2
    exact ih x (ord _ _ e) p

theorem negative {r : V → Nat} {N : Nat} (ord : Ordered A r)
    (bound : ∀ j, r j < N) (no : ¬ Path A s t) : ∀ j, ¬Active (back A s t) j := by
  classical
  apply acyclic (r:=fun j => if Path A s j then N + r j else r j)
  rintro x y (e|⟨rfl,rfl⟩)
  · have := ord _ _ e
    by_cases hx : Path A s x
    · simp [hx,Path.step hx e,this]
    · simp only [if_neg hx]; split <;> omega
  · simp [no,Path.refl]; have := bound x; omega

theorem positive (p : Path A s t) : Active (back A s t) s := by
  have aux : ∀ j, Path A s j → ∃ U : V → Prop, U s ∧ U j ∧
      ∀ i, U i → (i = j ∨ ∃ l, U l ∧ A i l) ∧ (i = s ∨ ∃ l, U l ∧ A l i) := by
    intro j q
    induction q with
    | refl => exact ⟨(· = s),rfl,rfl,fun _ h => ⟨Or.inl h,Or.inl h⟩⟩
    | @step i j _ e ih =>
      obtain ⟨U,u,v,h⟩ := ih
      refine ⟨fun z => U z ∨ z = j,Or.inl u,Or.inr rfl,?_⟩
      rintro z (hz|rfl)
      · obtain ⟨a,b⟩ := h z hz
        constructor
        · rcases a with rfl|⟨l,m,el⟩
          · exact .inr ⟨j,Or.inr rfl,e⟩
          · exact .inr ⟨l,Or.inl m,el⟩
        · rcases b with f|⟨l,m,el⟩
          · exact .inl f
          · exact .inr ⟨l,Or.inl m,el⟩
      · exact ⟨Or.inl rfl,Or.inr ⟨i,Or.inl v,e⟩⟩
  obtain ⟨U,u,v,h⟩ := aux t p
  refine ⟨U,u,fun z hz => ?_⟩
  obtain ⟨a,b⟩ := h z hz
  constructor
  · rcases a with f|⟨l,m,e⟩
    · exact ⟨s,u,.inr ⟨f,rfl⟩⟩
    · exact ⟨l,m,.inl e⟩
  · rcases b with f|⟨l,m,e⟩
    · exact ⟨t,v,.inr ⟨rfl,f⟩⟩
    · exact ⟨l,m,.inl e⟩

theorem capacity (a : Thin A) (sink : ∀ j, ¬A t j) : Thin (back A s t) := by
  rintro i ⟨x,y,z,p,q,r,d,e,f⟩
  by_cases h : i = t
  · subst i; simp [back,sink] at p q r; exact d (p.trans q.symm)
  · simp [back,h] at p q r; exact a i ⟨x,y,z,p,q,r,d,e,f⟩

theorem oneEdge (x y : Vertex V) :
    graph (back A s t) x y ↔ graph A x y ∨
      (x = (false,t,0) ∧ y = (true,s,0)) ∨ (x = (true,s,0) ∧ y = (false,t,0)) := by
  rcases x with ⟨_|_,j,l⟩ <;> rcases y with ⟨_|_,i,k⟩ <;>
    simp [graph,row,rev,back] <;> grind

theorem query {r : V → Nat} {N : Nat} (ord : Ordered A r) (bound : ∀ j, r j < N)
    (a : Thin A) (b : Thin (rev A)) (sink : ∀ j, ¬A t j) (src : ∀ j, ¬A j s) :
    (∀ x, Two (graph A) x) ∧
    (Core (graph (back A s t)) (false,s,0) ↔ Path A s t) ∧
    (¬Path A s t → ∀ x, Two (graph (back A s t)) x) := by
  have c := capacity (s:=s) a sink
  have d : Thin (rev (back A s t)) := by
    have e : rev (back A s t) = back (rev A) t s := by
      funext i j; simp [rev,back,and_comm]
    rw [e]
    exact capacity b src
  have neg := fun (h : ¬Path A s t) (x : Vertex V) =>
    show Two (graph (back A s t)) x from
      ⟨base x,fun m => negative ord bound h _ ((transfer c d x).mp m)⟩
  exact ⟨fun x => ⟨base x,fun m => acyclic ord _ ((transfer a b x).mp m)⟩,
    ⟨fun m => Classical.byContradiction fun h => (neg h _).2 m,
     fun p => (transfer c d _).mpr (positive p)⟩,neg⟩

-- A bounded simulation need only be fast on negative instances.
theorem cutoff {P : Prop} {cost limit : Nat} {answer : Prop}
    (correct : answer ↔ P) (fast : ¬P → cost ≤ limit) :
    ((limit < cost ∨ (cost ≤ limit ∧ answer)) ↔ P) := by
  constructor
  · rintro (slow|⟨_,yes⟩)
    · exact Classical.byContradiction fun h => Nat.not_lt.mpr (fast h) slow
    · exact correct.mp yes
  · intro h
    exact (Nat.lt_or_ge limit cost).imp_right fun u => ⟨u,correct.mpr h⟩
end SilentCore
