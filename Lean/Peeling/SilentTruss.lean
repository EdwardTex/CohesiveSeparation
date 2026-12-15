import SilentCore

/- The graph on the twins after eliminating the permanent private supports.
   A cross edge needs two more triangles, a central edge needs five. -/
namespace SilentTruss
open SilentCore
variable {V : Type}
abbrev Twin (V : Type) := V × Bool
def mate (x : Twin V) : Twin V := (x.1,!x.2)
def lift (G H : Dig V) (x y : Twin V) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (H x.1 y.1 ∧ (G x.1 y.1 ∨ x.2 = true ∨ y.2 = true))
structure Host (G H : Dig V) : Prop where
  sym : ∀ i j, H i j ↔ H j i
  irr : ∀ i, ¬H i i
  free : ∀ i j k, H i j → H i k → ¬ H j k
  sub : ∀ i j, G i j → H i j
  actual : ∀ i j, G i j ↔ G j i

def Five (P : V → Prop) := ∃ a b c d e, P a ∧ P b ∧ P c ∧ P d ∧ P e ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

structure Stable (G H : Dig V) (S : Dig (Twin V)) : Prop where
  sub : ∀ x y, S x y → lift G H x y
  sym : ∀ x y, S x y ↔ S y x
  central : ∀ x y, S x y → x.1 = y.1 → Five (fun z => S x z ∧ S y z)
  cross : ∀ x y, S x y → x.1 ≠ y.1 →
    ∃ u v, (S x u ∧ S y u) ∧ (S x v ∧ S y v) ∧ u ≠ v

def High (G H : Dig V) (i : V) :=
  ∃ S, Stable G H S ∧ S (i,false) (i,true)
variable {G H : Dig V} {S : Dig (Twin V)} {x y z : Twin V}

theorem four {P : V → Prop} {u v w t : V}
    (p : ∀ z, P z → z = u ∨ z = v ∨ z = w ∨ z = t) : ¬Five P := by
  rintro ⟨a,b,c,d,e,pa,pb,pc,pd,pe,rest⟩
  have ha := p a pa
  have hb := p b pb
  have hc := p c pc
  have hd := p d pd
  have he := p e pe
  grind

theorem projectFive {P : Twin V → Prop} {Q : V → Prop}
    (p : ∀ z, P z → Q z.1) (five : Five P) : Three Q := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,ha⟩ : ∃ a, Q a := by
    obtain ⟨x,_,_,_,_,m,_⟩ := five
    exact ⟨_,p x m⟩
  have h : ∃ b, ∀ c, Q c → c = a ∨ c = b := by
    by_cases ex : ∃ b, Q b ∧ a ≠ b
    · obtain ⟨b,hb,ne⟩ := ex
      refine ⟨b,fun c hc => ?_⟩
      by_cases eq : c = a
      · exact .inl eq
      exact .inr (Classical.byContradiction fun f => no ⟨a,b,c,ha,hb,hc,ne,Ne.symm eq,Ne.symm f⟩)
    · exact ⟨a,fun c hc => .inl (Classical.byContradiction fun f => ex ⟨c,hc,Ne.symm f⟩)⟩
  obtain ⟨b,hb⟩ := h
  refine four (u:=(a,false)) (v:=(a,true)) (w:=(b,false)) (t:=(b,true)) ?_ five
  rintro ⟨c,i⟩ hc
  have hc' : c = a ∨ c = b := hb c (p _ hc)
  cases i <;> simp <;> exact hc'

theorem other (h : Host G H) (s : Stable G H S) (m : S x y) (ne : x.1 ≠ y.1)
    (u : S x z) (v : S y z) : z = mate x ∨ z = mate y := by
  have a := (Or.resolve_left (s.sub _ _ m) (fun e => ne e.1)).1
  have aux : ∀ w : Twin V, S w z → z = mate w ∨ H w.1 z.1 := by
    rintro ⟨i,b⟩ f
    rcases s.sub _ _ f with ⟨l,d⟩|g
    · left
      rcases z with ⟨j,c⟩
      cases b <;> cases c <;> simp_all [mate]
    · exact .inr g.1
  rcases aux x u with e|b
  · exact .inl e
  rcases aux y v with e|c
  · exact .inr e
  exact (h.free _ _ _ a b c).elim

theorem fill (h : Host G H) (s : Stable G H S) (m : S x y) (ne : x.1 ≠ y.1) :
    (S x (mate x) ∧ S y (mate x)) ∧ (S x (mate y) ∧ S y (mate y)) := by
  obtain ⟨u,v,⟨a,b⟩,⟨c,d⟩,k⟩ := s.cross _ _ m ne
  have p := other h s m ne a b
  have q := other h s m ne c d
  grind

theorem full (h : Host G H) (s : Stable G H S) (m : S x y) (ne : x.1 ≠ y.1) :
    G x.1 y.1 ∧ S (y.1,false) (y.1,true) := by
  have f := fill h s m ne
  have w := (s.sym _ _).mp f.1.2
  have u := (fill h s w ne).2.1
  have corner : S (x.1,false) (y.1,false) := by
    rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩
    · exact m
    · exact f.2.1
    · exact w
    · exact u
  have adj := s.sub _ _ corner
  simp [lift,ne] at adj
  refine ⟨adj.2,?_⟩
  rcases y with ⟨j,_|_⟩
  · exact f.2.2
  · exact (s.sym _ _).mp f.2.2

theorem project (h : Host G H) (s : Stable G H S) (i : V)
    (m : S (i,false) (i,true)) :
    Three (fun j => S (j,false) (j,true) ∧ G i j) := by
  refine projectFive ?_ (s.central _ _ m rfl)
  rintro ⟨j,b⟩ ⟨a,c⟩
  have ne : i ≠ j := by
    intro eq
    subst j
    have u := s.sub _ _ a
    have v := s.sub _ _ c
    cases b <;> simp [lift,h.irr] at u v
  exact (full h s a ne).symm

def induced (G : Dig V) (U : V → Prop) (x y : Twin V) :=
  U x.1 ∧ U y.1 ∧ ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G x.1 y.1)

theorem expand (h : Host G H) {U : V → Prop}
    (valid : ∀ i, U i → Three (fun j => U j ∧ G i j)) :
    Stable G H (induced G U) := by
  constructor
  · rintro x y ⟨_,_,m|m⟩
    · exact Or.inl m
    · exact Or.inr ⟨h.sub _ _ m,Or.inl m⟩
  · intro x y
    simp only [induced]
    have := h.actual x.1 y.1
    grind
  · rintro ⟨i,b⟩ ⟨j,c⟩ ⟨p,_,_⟩ eq
    change i = j at eq
    subst j
    obtain ⟨u,v,w,⟨a,au⟩,⟨d,ad⟩,⟨e,ae⟩,uv,uw,vw⟩ := valid _ p
    change U i at p
    change G i u at au
    change G i v at ad
    change G i w at ae
    exact ⟨(u,false),(u,true),(v,false),(v,true),(w,false),
      by simp [induced,p,a,d,e,au,ad,ae,uv,uw,vw]⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ ⟨p,q,g⟩ ne
    have m : G i j := g.resolve_left (fun a => ne a.1)
    change i ≠ j at ne
    change U i at p
    change U j at q
    exact ⟨(i,!b),(j,!c),by simp [induced,p,q,m,(h.actual _ _).mp m,ne]⟩

theorem transfer (h : Host G H) (i : V) : High G H i ↔ Core G i := by
  constructor
  · rintro ⟨S,s,m⟩
    exact ⟨fun j => S (j,false) (j,true),m,project h s⟩
  · rintro ⟨U,p,valid⟩
    exact ⟨induced G U,expand h valid,p,p,Or.inl ⟨rfl,by simp⟩⟩

theorem noStable (h : Host G H) (none : ∀ i, ¬Core G i)
    (s : Stable G H S) (x y : Twin V) : ¬S x y := by
  intro m
  by_cases eq : x.1 = y.1
  · apply none x.1
    apply (transfer h _).mp
    refine ⟨S,s,?_⟩
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    change i = j at eq
    subst j
    have u := s.sub _ _ m
    cases b <;> cases c <;> simp [lift,h.irr] at u
    · exact m
    · exact (s.sym _ _).mp m
  · exact none _ ((transfer h _).mp ⟨S,s,(full h s m eq).2⟩)

theorem host {A B : Dig V} (inc : ∀ i j, A i j → B i j) :
    Host (graph A) (graph B) := by
  refine ⟨SilentCore.symm,fun i g => g.1 rfl,?_,?_,SilentCore.symm⟩
  · intro x y z a b c
    have p := a.1
    have q := b.1
    have r := c.1
    cases ex : x.1 <;> cases ey : y.1 <;> cases ez : z.1 <;> simp_all
  · intro x y e
    refine ⟨e.1,?_⟩
    have f := e.2
    cases ex : x.1 <;> simp [ex,row,rev] at f ⊢ <;> grind

theorem backQuery {A B : Dig V} {r : V → Nat} {N : Nat} {s t : V}
    (ord : Ordered A r) (bound : ∀ j, r j < N) (a : Thin A) (b : Thin (rev A))
    (sink : ∀ j, ¬A t j) (src : ∀ j, ¬A j s) (inc : ∀ i j, back A s t i j → B i j) :
    (High (graph (back A s t)) (graph B) (false,s,0) ↔ Path A s t) ∧
    (¬Path A s t → ∀ D, Stable (graph (back A s t)) (graph B) D → ∀ x y, ¬D x y) := by
  have q := query ord bound a b sink src
  exact ⟨(transfer (host inc) _).trans q.2.1,
    fun n _ st => noStable (host inc) (fun i => (q.2.2 n i).2) st⟩
end SilentTruss
