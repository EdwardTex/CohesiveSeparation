import Std

namespace MenuShift

-- A batch comes with its cost and equality of reply vectors.
structure Menu (X I : Type) where
  cost : I → Nat
  same : I → X → X → Prop

variable {X Y I G : Type}

def flat (P U : X → Prop) := ∀ x, U x → ∀ y, U y → (P x ↔ P y)

def decideIn (M : Menu X I) (P : X → Prop) : Nat → Nat → (X → Prop) → Prop
  | 0, _, U => flat P U
  | r+1, k, U => flat P U ∨ ∃ i, M.cost i ≤ k ∧ ∀ x, U x →
      decideIn M P r (k-M.cost i) (fun y => U y ∧ M.same i x y)

def extend (N : Menu Y I) (a : G → Y → Bool) : Menu Y (I × List G) where
  cost q := N.cost q.1 + q.2.length
  same q y z := N.same q.1 y z ∧ ∀ g ∈ q.2, a g y = a g z

variable {M : Menu X I} {N : Menu Y I} {a : G → Y → Bool}
  {P U : X → Prop} {Q V : Y → Prop} {k r : Nat}

structure Copy (M : Menu X I) (N : Menu Y I) (a : G → Y → Bool)
    (P : X → Prop) (Q : Y → Prop) where
  embed : X → Y
  cost : ∀ i, M.cost i = N.cost i
  label : ∀ x, Q (embed x) ↔ P x
  carry : ∀ i x z, M.same i x z → N.same i (embed x) (embed z)
  constant : ∀ g x z, a g (embed x) = a g (embed z)
  twin : X → G → Y
  neg : ∀ x g, ¬Q (twin x g)
  silent : ∀ i x z g, M.same i x z → N.same i (embed x) (twin z g)
  other : ∀ x z g h, h ≠ g → a h (embed x) = a h (twin z g)
  refl : ∀ i x, M.same i x x

theorem leaf (h : flat P U) : decideIn M P r k U := by
  cases r
  · exact h
  · exact Or.inl h

theorem remove [DecidableEq G] (xs paid : List G) (nd : xs.Nodup) :
    ∃ ys : List G, ys.Nodup ∧ ys.length ≤ xs.length ∧ xs.length ≤ ys.length + paid.length ∧
      ∀ g ∈ ys, g ∈ xs ∧ g ∉ paid := by
  induction paid generalizing xs with
  | nil => exact ⟨xs,nd,by simp⟩
  | cons a tail ih =>
    obtain ⟨ys,un,l,b,e⟩ := ih (xs.erase a) (nd.erase a)
    have h : (xs.erase a).length ≤ xs.length := (List.erase_sublist ..).length_le
    have d : xs.length ≤ (xs.erase a).length + 1 := by
      by_cases m : a ∈ xs
      · rw [List.length_erase_of_mem m]; omega
      · simp [List.erase_of_not_mem m]
    refine ⟨ys,un,by omega,by simp only [List.length_cons]; omega,?_⟩
    intro g t
    obtain ⟨s,n⟩ := e g t
    have ne : g ≠ a := by intro r; subst g; exact (List.Nodup.not_mem_erase nd) s
    exact ⟨List.mem_of_mem_erase s,by simp [n,ne]⟩

theorem budget {j : Nat} (s : decideIn M P r k U) (h : k ≤ j) : decideIn M P r j U := by
  induction r generalizing k j U with
  | zero => exact s
  | succ r ih =>
    rcases s with f | ⟨i,b,e⟩
    · exact Or.inl f
    exact Or.inr ⟨i,by omega,fun x u => ih (e x u) (by omega)⟩


theorem restrict (c : Copy M N a P Q) (sol : decideIn (extend N a) Q r k V)
    (left : List G) (nd : left.Nodup) (p : ∃ x, U x ∧ P x)
    (inc : ∀ x, U x → V (c.embed x))
    (live : ∀ x, U x → P x → ∀ g ∈ left, V (c.twin x g)) :
    left.length ≤ k ∧ decideIn M P r (k-left.length) U := by
  classical
  have base : ∀ (U : X → Prop) (V : Y → Prop) (gs : List G),
      (∃ x, U x ∧ P x) → (∀ x, U x → V (c.embed x)) →
      (∀ x, U x → P x → ∀ g ∈ gs, V (c.twin x g)) →
      flat Q V → gs.length = 0 ∧ flat P U := by
    rintro u v gs ⟨x,h,b⟩ e t f
    constructor
    · cases gs with
      | nil => rfl
      | cons g _ =>
        exact (c.neg x g ((f _ (e _ h) _ (t _ h b g (by simp))).mp ((c.label x).mpr b))).elim
    · exact fun y hy z hz => (c.label y).symm.trans ((f _ (e _ hy) _ (e _ hz)).trans (c.label z))
  induction r generalizing k U V left with
  | zero =>
    obtain ⟨l,h⟩ := base U V left p inc live sol
    exact ⟨by omega,leaf h⟩
  | succ r ih =>
    rcases sol with h | ⟨⟨i,gs⟩,b,sub⟩
    · obtain ⟨l,f⟩ := base U V left p inc live h
      exact ⟨by omega,leaf f⟩
    obtain ⟨rem,d,_,bill,e⟩ := remove left gs nd
    have branch (x : X) (u : U x)
        (q : ∃ z, (U z ∧ M.same i x z) ∧ P z) :=
      ih (sub (c.embed x) (inc _ u)) rem d q
        (fun z h => ⟨inc _ h.1,c.carry i x z h.2,fun g _ => c.constant g x z⟩)
        (fun z h pos g m => ⟨live _ h.1 pos g (e _ m).1,
          c.silent i x z g h.2,fun j hj => c.other x z g j
            (by intro eq; subst j; exact (e _ m).2 hj)⟩)
    obtain ⟨x,u,v⟩ := p
    have pay := (branch x u ⟨x,⟨u,c.refl i x⟩,v⟩).1
    change N.cost i + gs.length ≤ k at b
    change rem.length ≤ k - (N.cost i + gs.length) at pay
    have eq := c.cost i
    refine ⟨by omega, Or.inr ⟨i,by omega,?_⟩⟩
    intro z h
    by_cases t : ∃ w, (U w ∧ M.same i z w) ∧ P w
    · apply budget (branch z h t).2
      change k - (N.cost i + gs.length) - rem.length ≤ _
      omega
    · exact leaf (fun w hw y hy => ⟨fun l => (t ⟨w,hw,l⟩).elim,fun l => (t ⟨y,hy,l⟩).elim⟩)

structure Readout (M : Menu X I) (N : Menu Y I) (a : G → Y → Bool)
    (P : X → Prop) (Q : Y → Prop) (gs : List G) where
  row : Y → X
  normal : Y → Prop
  cost : ∀ i, M.cost i = N.cost i
  label : ∀ y, normal y → (Q y ↔ P (row y))
  carry : ∀ i y z, normal y → normal z → N.same i y z → M.same i (row y) (row z)
  classify : ∀ y z, (∀ g ∈ gs, a g y = a g z) → (normal y ↔ normal z)
  outside : ∀ y z, ¬normal y → (∀ g ∈ gs, a g y = a g z) → (Q y ↔ Q z)

variable {gs : List G}

theorem inside (c : Readout M N a P Q gs) (s : decideIn M P r k U)
    (e : ∀ y, V y → c.normal y ∧ U (c.row y)) : decideIn (extend N a) Q r k V := by
  have h : ∀ {U V}, (∀ y, V y → c.normal y ∧ U (c.row y)) → flat P U → flat Q V := fun {_ _} e f y u z v =>
    (c.label y (e y u).1).trans ((f _ (e y u).2 _ (e z v).2).trans (c.label z (e z v).1).symm)
  induction r generalizing k U V with
  | zero => exact h e s
  | succ r ih =>
    rcases s with f | ⟨i,b,sub⟩
    · exact leaf (h e f)
    refine Or.inr ⟨(i,[]),by simpa [extend,← c.cost] using b,?_⟩
    intro y u
    rw [show (extend N a).cost (i,[]) = M.cost i by simp [extend, c.cost]]
    apply ih (sub _ (e y u).2)
    exact fun z v => ⟨(e z v.1).1,(e z v.1).2,c.carry i y z (e y u).1 (e z v.1).1 v.2.1⟩

theorem lift (c : Readout M N a P Q gs)
    (s : decideIn M P (r+1) k (fun _ => True)) (non : ¬flat P (fun _ => True)) :
    decideIn (extend N a) Q (r+1) (k+gs.length) (fun _ => True) := by
  obtain ⟨i,b,sub⟩ := Or.resolve_left s non
  refine Or.inr ⟨(i,gs),by simp [extend,← c.cost,b],?_⟩
  intro y _
  by_cases n : c.normal y
  · have eq : k+gs.length-(extend N a).cost (i,gs) = k-M.cost i := by
      simp [extend,← c.cost]
      omega
    rw [eq]
    apply inside c (sub (c.row y) trivial)
    intro z v
    have m := (c.classify y z v.2.2).mp n
    exact ⟨m,trivial,c.carry i y z n m v.2.1⟩
  · exact leaf (fun z h w l => (c.outside y z n h.2.2).symm.trans (c.outside y w n l.2.2))

theorem exactCost (c : Copy M N a P Q) (d : Readout M N a P Q gs)
    (nd : gs.Nodup) (non : ¬flat P (fun _ => True)) (p : ∃ x, P x) :
    decideIn (extend N a) Q (r+1) k (fun _ => True) ↔
    gs.length ≤ k ∧ decideIn M P (r+1) (k-gs.length) (fun _ => True) := by
  constructor
  · intro s
    obtain ⟨x,h⟩ := p
    exact restrict c s gs nd ⟨x,trivial,h⟩ (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  · rintro ⟨l,s⟩
    exact budget (lift d s non) (by omega)

end MenuShift
