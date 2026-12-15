import TileColors

/- Exact Pareto frontier of the two support demands in the absence of a live tile.
   Private monochromatic triangles protect low demands without enabling mixed ones. -/
namespace TilePeel
variable {E F : Type} {I : F → E → Prop} {main : F → Prop}
  {B : Inventory I} {col : F → Bool} {P X : E → Prop} {base need : Bool → Nat}

def Seen (I : F → E → Prop) (P : E → Prop) (col : F → Bool) (e : E) (c : Bool) :=
  ∃ a, I a e ∧ Full I P a ∧ col a = c

structure Sparse (I : F → E → Prop) (main : F → Prop) (col : F → Bool) : Prop where
  leaf : ∀ a, ¬main a → ∃ e, I a e ∧ ∀ b, I b e → b = a
  thin : ∀ a, main a → ∃ e, I a e ∧ ∀ b, main b → I b e → col b = col a → b = a

theorem bigPair (g : Mixed B P col base need X) {c : Bool} (h : base c+2 ≤ need c)
    {e : E} (x : X e) :
    ∃ a b, (I a e ∧ Full I X a ∧ col a = c) ∧
      (I b e ∧ Full I X b ∧ col b = c) ∧ a ≠ b := by
  have k := (g _ x).2 c
  rw [List.countP_eq_length_filter] at k
  have n := (B.unique X e).sublist
    (List.filter_sublist (p:=fun a => col a == c) (l:=B.cells X e))
  obtain ⟨a,b,m,w,d⟩ := (pair n).mp (by omega)
  simp only [List.mem_filter,B.mem,beq_iff_eq] at m w
  exact ⟨a,b,⟨m.1.1,m.1.2,m.2⟩,⟨w.1.1,w.1.2,w.2⟩,d⟩

theorem ceiling (s : Sparse I main col) {e : E} (p : InMixed B P col base need e)
    (c : Bool) : need c ≤ base c+1 := by
  obtain ⟨X,x,g⟩ := p
  apply Classical.byContradiction
  intro no
  have two := fun f (k : X f) => bigPair g (c:=c) (by omega) k
  have active : ∀ a, Full I X a → main a := by
    intro a m
    apply Classical.byContradiction
    intro y
    obtain ⟨f,l,z⟩ := s.leaf a y
    obtain ⟨u,v,i,j,d⟩ := two f (m f l)
    exact d ((z u i.1).trans (z v j.1).symm)
  obtain ⟨a,_,⟨_,m,co⟩,_⟩ := two e x
  obtain ⟨f,l,z⟩ := s.thin a (active a m)
  obtain ⟨u,v,i,j,d⟩ := two f (m f l)
  exact d ((z u (active u i.2.1) i.1 (i.2.2.trans co.symm)).trans
    (z v (active v j.2.1) j.1 (j.2.2.trans co.symm)).symm)

theorem strip (s : Sparse I main col) {H : Type} {J : H → E → Prop} {hue : H → Bool}
    (core : ∀ a, main a → ∃ j, hue j = col a ∧ ∀ f, J j f ↔ I a f) (C : Inventory J)
    {e : E} (p : InMixed B P col base (plus base) e) :
    InMixed C P hue base (plus base) e := by
  obtain ⟨X,x,g⟩ := p
  refine ⟨X,x,paint_iff.mpr (fun f k => ?_)⟩
  obtain ⟨u,v⟩ := paint_iff.mp g f k
  refine ⟨u,fun c => ?_⟩
  obtain ⟨a,l,m,z⟩ := v c
  have real : main a := by
    apply Classical.byContradiction
    intro aux
    obtain ⟨w,y,unique⟩ := s.leaf a aux
    obtain ⟨b,i,_,co⟩ := (paint_iff.mp g w (m w y)).2 (!c)
    rw [unique b i,z] at co
    cases c <;> contradiction
  obtain ⟨j,u,edges⟩ := core a real
  exact ⟨j,(edges f).mpr l,fun w y => m w ((edges w).mp y),u.trans z⟩

theorem frontier (s : Sparse I main col) {e : E} (p : P e)
    (no : ¬InMixed B P col base (plus base) e) :
    InMixed B P col base need e ↔
      (∀ c, need c ≤ base c) ∨
      ∃ c, Seen I P col e c ∧ need c ≤ base c+1 ∧ need (!c) ≤ base (!c) := by
  constructor
  · intro m
    have hi := ceiling s m
    obtain ⟨X,x,g⟩ := m
    by_cases all : ∀ c, need c ≤ base c
    · exact .inl all
    have ex : ∃ c, base c < need c := by
      apply Classical.byContradiction
      intro n
      exact all fun c => Nat.le_of_not_gt (fun v => n ⟨c,v⟩)
    obtain ⟨c,u⟩ := ex
    have t := (g e x).2 c
    obtain ⟨a,v,z⟩ := List.countP_pos_iff.mp
      (show 0 < (B.cells X e).countP (fun a => col a == c) by omega)
    obtain ⟨l,y⟩ := (B.mem _ _ _).mp v
    refine .inr ⟨c,⟨a,l,fun f b => (g f (y f b)).1,beq_iff_eq.mp z⟩,hi c,?_⟩
    apply Classical.byContradiction
    intro n
    apply no
    refine ⟨X,x,fun f b => ⟨(g f b).1,fun d => Nat.le_trans ?_ ((g f b).2 d)⟩⟩
    unfold plus
    cases c <;> cases d <;> simp at * <;> omega
  · rintro (h|⟨c,⟨a,v,m,z⟩,k,u⟩)
    · exact ⟨P,p,fun _ b => ⟨b,fun c => Nat.le_trans (h c) (Nat.le_add_right _ _)⟩⟩
    refine ⟨I a,v,fun f b => ⟨m f b,fun d => ?_⟩⟩
    by_cases eq : d = c
    · subst d
      have cnt : 0 < (B.cells (I a) f).countP (fun a => col a == c) :=
        List.countP_pos_iff.mpr ⟨a,(B.mem _ _ _).mpr ⟨b,fun _ w => w⟩,beq_iff_eq.mpr z⟩
      omega
    · have other : d = (!c) := by cases d <;> cases c <;> simp_all
      subst d
      exact Nat.le_trans u (Nat.le_add_right _ _)
end TilePeel
