import DemandCycle

namespace MutualSupport
variable {V A : Type}

structure Host (V A : Type) where
  col : V → A
  need : A → A → Prop
  adj : V → V → Prop
  sym : ∀ {u v}, adj u v → adj v u

variable (G : Host V A)

def Step (S : V → Prop) (u : V) :=
  ∀ b, G.need (G.col u) b → ∃ v, G.adj u v ∧ G.col v = b ∧ S v

def Live (u : V) := ∃ S : V → Prop, (∀ v, S v → Step G S v) ∧ S u

theorem unfoldLive {u} (h : Live G u) : Step G (Live G) u := by
  obtain ⟨S,ok,p⟩ := h
  intro b nb
  obtain ⟨v,e,c,t⟩ := ok u p b nb
  exact ⟨v,e,c,S,ok,t⟩

-- A message names a parent colour. No obligation to find a second
-- neighbour of that colour remains.
def Closed (R : V → A → Prop) :=
  ∀ u a, R u a → ∀ b, G.need (G.col u) b → b ≠ a →
    ∃ v, G.adj u v ∧ G.col v = b ∧ R v (G.col u)

def Msg (u : V) (a : A) :=
  ∃ R, Closed G R ∧ R u a

def Root (u : V) :=
  ∀ b, G.need (G.col u) b → ∃ v, G.adj u v ∧ G.col v = b ∧ Msg G v (G.col u)

theorem messages : Closed G (Msg G) := by
  rintro u a ⟨R,h,t⟩ b n d
  obtain ⟨v,e,c,p⟩ := h u a t b n d
  exact ⟨v,e,c,R,h,p⟩

theorem forget {u} (h : Root G u) (a) : Msg G u a := by
  refine ⟨fun v i => Root G v ∨ Msg G v i,?_,Or.inl h⟩
  intro v i p b n d
  obtain ⟨w,e,c,t⟩ := p.elim (fun r => r b n) (fun m => messages G v i m b n d)
  exact ⟨w,e,c,Or.inr t⟩

theorem reconstruct (u) : Live G u ↔ Root G u := by
  constructor
  · intro h b n
    obtain ⟨v,e,c,p⟩ := unfoldLive G h b n
    exact ⟨v,e,c,fun w _ => Live G w,fun _ _ q j f _ => unfoldLive G q j f,p⟩
  · intro h
    refine ⟨Root G,?_,h⟩
    intro v s b n
    obtain ⟨w,e,c,m⟩ := s b n
    refine ⟨w,e,c,?_⟩
    intro j f
    by_cases eq : j = G.col v
    · exact ⟨v,G.sym e,eq.symm,forget G s _⟩
    exact messages G w _ m j f eq

def Choice (f : A → V) :=
  (∀ i, G.col (f i) = i) ∧ ∀ i j, G.need i j → G.adj (f i) (f j)

def Part (u : V) := ∃ f, Choice G f ∧ f (G.col u) = u

theorem necessary {u} (h : Part G u) : Live G u := by
  obtain ⟨f,⟨c,e⟩,p⟩ := h
  refine ⟨fun v => ∃ i, f i = v,?_,G.col u,p⟩
  rintro _ ⟨i,rfl⟩ b n
  rw [c] at n
  exact ⟨f b,e i b n,c b,b,rfl⟩

-- A rooted tree certificate orients every type edge by a parent map.
structure Tree (r : A) where
  parent : A → A
  depth : A → Nat
  child : ∀ i, i ≠ r → G.need (parent i) i
  lower : ∀ i, i ≠ r → depth (parent i) < depth i
  cover : ∀ i j, G.need i j →
    (i ≠ r ∧ parent i = j) ∨ (j ≠ r ∧ parent j = i)

theorem treeExact (u : V) (T : Tree G (G.col u)) : Live G u ↔ Part G u := by
  refine ⟨?_,necessary G⟩
  intro h
  classical
  let W (i : A) := {v : V // G.col v = i ∧ Live G v}
  have next (i : A) (d : i ≠ G.col u) (w : W (T.parent i)) :
      ∃ v : W i, G.adj w.val v.val := by
    have n := T.child i d
    rw [← w.property.1] at n
    obtain ⟨v,e,c,p⟩ := unfoldLive G w.property.2 i n
    exact ⟨⟨v,c,p⟩,e⟩
  let base (i : A) (e : i = G.col u) : W i := ⟨u,e.symm,h⟩
  let wf := (measure T.depth).wf
  let body (i : A) (recall : ∀ j, T.depth j < T.depth i → W j) : W i :=
    if e : i = G.col u then base i e
    else Classical.choose (next i e (recall (T.parent i) (T.lower i e)))
  let pick := wf.fix (C := W) body
  have eq (i : A) : pick i = body i (fun j _ => pick j) :=
    WellFounded.fix_eq wf body i
  have link (i : A) (d : i ≠ G.col u) :
      G.adj (pick (T.parent i)).val (pick i).val := by
    conv => rhs; rw [eq i]; unfold body; rw [dif_neg d]
    exact Classical.choose_spec (next i d _)
  refine ⟨fun i => (pick i).val,⟨fun i => (pick i).property.1,?_⟩,?_⟩
  · intro i j n
    rcases T.cover i j n with ⟨d,rfl⟩ | ⟨d,rfl⟩
    · exact G.sym (link _ d)
    · exact link _ d
  · change (pick (G.col u)).val = u
    rw [eq]; simp [body, base]

end MutualSupport
