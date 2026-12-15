import TimeTiles
import BlockTools

/- Common degree-two computation. Witnesses may be disabled directly
   (a missing hyperedge) or by omitting one incident object. -/
namespace GateFamily
open TilePeel SilentCore Cone
variable {V E F G : Type} {I : F → E → Prop} {owner : F → V}
  {on : F → Prop} {P : E → Prop} {S : F → Prop}

def closed (I : F → E → Prop) (on S : F → Prop) :=
  ∀ f, S f → on f ∧ ∀ e, I f e → ∃ g, S g ∧ g ≠ f ∧ I g e
def live (I : F → E → Prop) (on : F → Prop) (x : E) :=
  ∃ S, closed I on S ∧ ∃ f, S f ∧ I f x
def ok (I : F → E → Prop) (P : E → Prop) (on : F → Prop) (f : F) :=
  on f ∧ Full I P f
def two (I : F → E → Prop) (P : E → Prop) (on : F → Prop) (X : E → Prop) :=
  ∀ x, X x → P x ∧ Many 2 (fun f => on f ∧ I f x ∧ Full I X f)

theorem follow (a : closed I on S) {f g : F} (u : S f) (p : Path (Tie I) f g) : S g := by
  induction p with
  | refl => exact u
  | step _ w l =>
    obtain ⟨e,m,_,v⟩ := w
    obtain ⟨b,t,n,h⟩ := (a _ l).2 e m
    exact v b h n ▸ t

theorem objects {x : E} :
    live I (ok I P on) x ↔ ∃ X, X x ∧ two I P on X := by
  constructor
  · rintro ⟨S,h,f,m,u⟩
    let X := fun e => ∃ a, S a ∧ I a e
    refine ⟨X,⟨f,m,u⟩,?_⟩
    rintro e ⟨a,l,i⟩
    obtain ⟨b,r,n,j⟩ := (h _ l).2 _ i
    refine ⟨(h _ l).1.2 e i,TimeWire.Stream.two (e:=b) (f:=a) ?_ ?_ n⟩
    · exact ⟨(h _ r).1.1,j,fun y v => ⟨_,r,v⟩⟩
    · exact ⟨(h _ l).1.1,i,fun y v => ⟨_,l,v⟩⟩
  · rintro ⟨X,m,h⟩
    obtain ⟨w,p,_⟩ := (h _ m).2
    refine ⟨fun a => on a ∧ Full I X a,?_,w 0,⟨(p 0).1,(p 0).2.2⟩,(p 0).2.1⟩
    rintro a ⟨l,q⟩
    refine ⟨⟨l,fun e i => (h _ (q e i)).1⟩,?_⟩
    intro e i
    obtain ⟨b,⟨t,s,g⟩,n⟩ := TimeWire.Stream.other a (h _ (q e i)).2
    exact ⟨b,⟨t,g⟩,n.symm,s⟩

/- A gate requests each of a family of clauses. All live gates form
   a postfixed point, permitting a control gate to depend on the output. -/
structure Layout (I : F → E → Prop) (owner : F → V)
    (ask : V → G → Prop) (src : G → V → Prop) : Prop where
  connected : ∀ f g, owner f = owner g → Path (Tie I) f g
  guard : ∀ i c, ask i c → ∃ f e, owner f = i ∧ I f e ∧
    ∀ g, I g e → g ≠ f → src c (owner g)
  supply : ∀ f e, I f e → (∃ g, I g e ∧ g ≠ f ∧ owner g = owner f) ∨
    ∃ c, ask (owner f) c ∧ ∀ j, src c j → ∃ g, I g e ∧ g ≠ f ∧ owner g = j

def stable (ask : V → G → Prop) (src : G → V → Prop) (enabled U : V → Prop) :=
  ∀ i, U i → enabled i ∧ ∀ c, ask i c → ∃ j, U j ∧ src c j

def ready (owner : F → V) (on : F → Prop) (i : V) := ∀ f, owner f = i → on f
variable {ask : V → G → Prop} {src : G → V → Prop} {U : V → Prop}
  {x : E} {i : V}

theorem project (w : Layout I owner ask src) (h : closed I on S) :
    stable ask src (ready owner on) (fun i => ∃ a, owner a = i ∧ S a) := by
  rintro j ⟨f,y,m⟩
  have all (b) (p : owner b = j) := follow h m (w.connected _ _ (y.trans p.symm))
  refine ⟨fun b p => (h _ (all b p)).1,?_⟩
  intro c a
  obtain ⟨b,e,l,u,g⟩ := w.guard j c a
  obtain ⟨d,z,n,v⟩ := (h _ (all b l)).2 _ u
  exact ⟨_,⟨d,rfl,z⟩,g _ v n⟩

theorem expand (w : Layout I owner ask src) (h : stable ask src (ready owner on) U) :
    closed I on (fun f => U (owner f)) := by
  intro f m
  refine ⟨(h _ m).1 _ rfl,fun e u => ?_⟩
  rcases w.supply f e u with ⟨g,v,n,q⟩|⟨c,a,b⟩
  · exact ⟨g,show U (owner g) from q.symm ▸ m,n,v⟩
  obtain ⟨j,l,s⟩ := (h _ m).2 c a
  obtain ⟨g,v,n,q⟩ := b j s
  exact ⟨g,show U (owner g) from q.symm ▸ l,n,v⟩

theorem value (w : Layout I owner ask src) (m : Mark I owner x i) :
    live I on x ↔ ∃ U, U i ∧ stable ask src (ready owner on) U := by
  constructor
  · rintro ⟨S,g,a,l,q⟩
    exact ⟨_,⟨a,m.2 _ q,l⟩,project w g⟩
  · rintro ⟨U,l,g⟩
    obtain ⟨a,u⟩ := m.1
    exact ⟨_,expand w g,a,(m.2 _ u).symm ▸ l,u⟩

theorem quiet (w : Layout I owner ask src)
    (n : ∀ U, stable ask src (ready owner on) U → ∀ i, ¬U i) : ¬live I on x := by
  rintro ⟨S,g,a,l,_⟩
  exact n _ (project w g) _ ⟨a,rfl,l⟩

theorem circuit {C : TileCircuit.Circuit V G} {T : V → Prop}
    (w : Layout I owner C.asks C.input) (m : Mark I owner x i)
    (q : TileCircuit.Eval C T) : live I (fun _ => True) x ↔ T i := by
  rw [value w m]
  constructor
  · rintro ⟨U,p,h⟩
    clear m
    induction i using (measure C.rank).wf.induction with
    | h i ih =>
      apply (q i).mpr
      intro c a
      obtain ⟨j,u,v⟩ := (h i p).2 c a
      exact ⟨j,v,ih j (C.decreases _ _ _ a v) u⟩
  · exact fun t => ⟨T,t,fun j u => ⟨fun _ _ => trivial,fun c a =>
        let ⟨l,v,p⟩ := (q j).mp u c a
        ⟨l,p,v⟩⟩⟩

structure Feedback (ask : V → G → Prop) (src : G → V → Prop)
    (root out : V) (rank : V → Nat) (T : V → Prop) : Prop where
  ctrl : ∀ U : V → Prop, (∀ c, ask root c → ∃ j, U j ∧ src c j) ↔ U out
  asks : ∀ i, i ≠ root → ∃ c, ask i c
  order : ∀ i c j, i ≠ root → ask i c → src c j → rank j < rank i
  initial : T root
  eval : ∀ i, i ≠ root → (T i ↔ ∀ c, ask i c → ∃ j, T j ∧ src c j)

variable {root out : V} {rank : V → Nat} {T : V → Prop}
theorem feedback (w : Layout I owner ask src)
    (h : Feedback ask src root out rank T)
    (up : ∀ j, j ≠ root → ready owner on j)
    (m : Mark I owner x root) :
    (live I on x ↔ ready owner on root ∧ T out) ∧
    (¬ (ready owner on root ∧ T out) → ∀ y, ¬live I on y) := by
  have test (W : V → Prop) (g : stable ask src (ready owner on) W) (j) (l : W j) :
      T j ∧ W root := by
    induction j using (measure rank).wf.induction with
    | h j ih =>
      by_cases e : j = root
      · subst j; exact ⟨h.initial,l⟩
      obtain ⟨c,a⟩ := h.asks j e
      obtain ⟨v,p,q⟩ := (g j l).2 c a
      refine ⟨(h.eval j e).mpr ?_,(ih v (h.order _ _ _ e a q) p).2⟩
      intro d b
      obtain ⟨u,z,f⟩ := (g j l).2 d b
      exact ⟨u,(ih u (h.order _ _ _ e b f) z).1,f⟩
  have neg (n : ¬(ready owner on root ∧ T out)) (y : E) : ¬live I on y := by
    apply quiet w
    intro W g j a
    have l := (test _ g j a).2
    exact n ⟨(g _ l).1,(test _ g out ((h.ctrl W).mp (g _ l).2)).1⟩
  refine ⟨⟨fun v => Classical.byContradiction (fun n => neg n _ v),?_⟩,neg⟩
  rintro ⟨a,b⟩
  apply (value w m).mpr
  refine ⟨T,h.initial,?_⟩
  intro j v
  by_cases e : j = root
  · subst j
    exact ⟨a,(h.ctrl _).mpr b⟩
  exact ⟨up j e,(h.eval _ e).mp v⟩

end GateFamily
