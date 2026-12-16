import Std

/- Internal gates require an actual predecessor as well as all input
   clauses. At a true input the end socket closes the path. -/
namespace KernelGate

variable {V I : Type}

structure Net (V I : Type) where
  root : V
  rank : V → Nat
  bound : ∀ x, rank x ≤ rank root
  required : V → I → Prop
  edge : V → I → V → Prop
  order : ∀ x i y, edge x i y → rank y < rank x
  used : ∀ x i y, edge x i y → required x i
  nonempty : ∀ x, ∃ i, required x i
  terminal : V → Prop
  final : ∀ x, terminal x → ∀ i y, ¬ edge x i y

variable (G : Net V I)

def accepts (T : V → Prop) := ∀ x, T x ↔
  G.terminal x ∨ ∀ i, G.required x i → ∃ y, G.edge x i y ∧ T y

def stable (on : Prop) (S : V → Prop) := ∀ x, S x →
  ((x = G.root ∧ on) ∨ ∃ y i, S y ∧ G.edge y i x) ∧
  ((G.terminal x ∧ on) ∨ ∀ i, G.required x i → ∃ y, G.edge x i y ∧ S y)

variable {T S : V → Prop} {on : Prop}

theorem sound (a : accepts G T) (h : stable G on S) :
    ∀ x, S x → T x := by
  suffices ∀ n x, G.rank x < n → S x → T x from fun x => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x p; omega
  | succ n ih =>
    intro x p t
    apply (a x).mpr
    rcases (h x t).2 with u|u
    · exact .inl u.1
    right
    intro i r
    obtain ⟨y,e,z⟩ := u i r
    have := G.order _ _ _ e
    exact ⟨y,e,ih y (by omega) z⟩

theorem source (h : stable G on S) {x : V} (m : S x) :
    S G.root ∧ on := by
  have back : ∀ n x, G.rank G.root < G.rank x + n → S x → S G.root ∧ on := by
    intro n
    induction n with
    | zero =>
      intro y p t
      have := G.bound y
      omega
    | succ n ih =>
      intro y p t
      rcases (h _ t).1 with ⟨eq,u⟩|⟨z,i,v,e⟩
      · exact ⟨eq ▸ t,u⟩
      have := G.order _ _ _ e
      exact ih z (by omega) v
  exact back (G.rank G.root + 1) x (by omega) m

inductive Chosen (T : V → Prop) : V → Prop
  | output : T G.root → Chosen T G.root
  | input {x y i} : Chosen T x → G.edge x i y → T y → Chosen T y

theorem build (a : accepts G T) (o : on) : stable G on (Chosen G T) := by
  intro x h
  have t : T x := by
    cases h with
    | output p => exact p
    | input _ _ p => exact p
  constructor
  · cases h with
    | output => exact .inl ⟨rfl,o⟩
    | input c d _ => exact .inr ⟨_,_,c,d⟩
  · rcases (a _).mp t with q|q
    · exact .inl ⟨q,o⟩
    right
    intro i r
    obtain ⟨y,e,p⟩ := q i r
    exact ⟨y,e,.input h e p⟩

theorem test (a : accepts G T) :
    (∃ S x, stable G on S ∧ S x) ↔ on ∧ T G.root := by
  constructor
  · rintro ⟨S,x,h,m⟩
    obtain ⟨p,b⟩ := source G h m
    exact ⟨b,sound G a h _ p⟩
  · rintro ⟨o,t⟩
    exact ⟨_,_,build G a o,.output t⟩

theorem reachesEnd (h : stable G on S) : ∀ x, S x → ∃ z, S z ∧ G.terminal z ∧ on := by
  suffices ∀ n x, G.rank x < n → S x → ∃ z, S z ∧ G.terminal z ∧ on from
    fun x => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x p; omega
  | succ n ih =>
    intro x p t
    rcases (h x t).2 with u|u
    · exact ⟨x,t,u⟩
    obtain ⟨i,r⟩ := G.nonempty x
    obtain ⟨y,e,z⟩ := u i r
    have := G.order _ _ _ e
    exact ih y (by omega) z

-- The two endpoints may be different switches in the matrix reduction.
theorem matrix {A B : Type} (M : A → B → Prop) (U : A → Prop) (W : B → Prop) :
    (∃ (R : A → Prop) (C : B → Prop), (∃ a, R a) ∧ (∀ a, R a → U a ∧ ∃ b, M a b ∧ C b) ∧
      (∀ b, C b → W b ∧ ∃ a, M a b ∧ R a)) ↔ ∃ a b, U a ∧ W b ∧ M a b := by
  constructor
  · rintro ⟨R,C,⟨a,r⟩,h,k⟩
    obtain ⟨u,b,e,c⟩ := h _ r
    exact ⟨a,b,u,(k _ c).1,e⟩
  · rintro ⟨a,b,u,w,e⟩
    exact ⟨(· = a),(· = b),⟨a,rfl⟩,by rintro _ rfl; exact ⟨u,b,e,rfl⟩,
      by rintro _ rfl; exact ⟨w,a,e,rfl⟩⟩

end KernelGate
