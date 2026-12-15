import DeltaFamily

/- Rank-four padding and the output cutoff. Abstract labels need agree
   on at most one test for any two distinct choices in the same block. -/
namespace SelectorPadding
open DeltaFamily
variable {V B J Q : Type}

def hits (H : Family V) (T : SetOf V) :=
  ∀ e, H e → ∃ x, T x ∧ e x
def minimal (H : Family V) (T : SetOf V) :=
  hits H T ∧ ∀ U, sub U T → hits H U → sub T U
def small (T : SetOf V) :=
  ∃ L : List V, L.length ≤ 4 ∧ ∀ x, T x → x ∈ L
def listSmall (H : Family V) : Family V := fun T => minimal H T ∧ small T

theorem shrink {H : Family V} {T : SetOf V} (h : hits H T) (D : List V)
    (all : ∀ x, x ∈ D) : ∃ U, sub U T ∧ minimal H U := by
  have step : ∀ L : List V, ∀ S, hits H S → ∃ U, sub U S ∧ hits H U ∧
      ∀ R, sub R U → hits H R → ∀ x ∈ L, U x → R x := by
    intro L
    induction L with
    | nil => exact fun S s => ⟨S,reflSub _,s,by simp⟩
    | cons x L ih =>
      intro S p
      by_cases q : ∃ W, sub W S ∧ hits H W ∧ ¬W x
      · obtain ⟨W,r,u,n⟩ := q
        obtain ⟨U,l,h,k⟩ := ih W u
        refine ⟨U,comp l r,h,?_⟩
        intro R a b y e m
        rcases List.mem_cons.mp e with rfl|f
        · exact (n (l _ m)).elim
        exact k R a b y f m
      · obtain ⟨U,l,h,k⟩ := ih S p
        refine ⟨U,l,h,?_⟩
        intro R a b y e m
        rcases List.mem_cons.mp e with rfl|f
        · exact Classical.byContradiction fun n => q ⟨R,comp a l,b,n⟩
        exact k R a b y f m
  obtain ⟨U,l,p,z⟩ := step D T h
  exact ⟨U,l,p,fun R a b x => z R a b x (all x)⟩

theorem cutoff (H : Family V) (D : List V) (all : ∀ x, x ∈ D) :
    (∃ T, minimal H T ∧ ¬small T) ↔
      ∃ S, minimal (listSmall H) S ∧ ¬H S := by
  constructor
  · rintro ⟨T,m,n⟩
    have p : hits (listSmall H) (fun x => ¬T x) := by
      intro U u
      apply Classical.byContradiction
      intro no
      have s : sub U T := fun x a => Classical.byContradiction fun b => no ⟨x,b,a⟩
      exact n ((antisym s (m.2 U s u.1.1)) ▸ u.2)
    obtain ⟨S,l,h⟩ := shrink p D all
    refine ⟨S,h,fun g => ?_⟩
    obtain ⟨x,a,b⟩ := m.1 _ g
    exact l x b a
  · rintro ⟨S,m,n⟩
    have p : hits H (fun x => ¬S x) := by
      intro e u
      apply Classical.byContradiction
      intro no
      have l : sub e S := fun x a => Classical.byContradiction fun b => no ⟨x,b,a⟩
      have a : hits (listSmall H) e := by
        intro T h
        obtain ⟨x,b,c⟩ := h.1.1 e u
        exact ⟨x,c,b⟩
      exact n ((antisym l (m.2 _ l a)) ▸ u)
    obtain ⟨T,l,h⟩ := shrink p D all
    refine ⟨T,h,fun g => ?_⟩
    obtain ⟨x,a,b⟩ := m.1 _ ⟨h,g⟩
    exact l x b a

structure Test (V B J Q : Type) where
  block : V → B
  edge : J → SetOf V
  tag : J → V → Q
  default : Q
  separate : ∀ x y i j, block x = block y → x ≠ y →
    tag i x = tag i y → tag j x = tag j y → i = j
  covers : ∀ b, ∃ j, ∀ x, edge j x ↔ block x = b

variable {P : Test V B J Q} {S : SetOf V}

def pad (P : Test V B J Q) : Family V := fun e =>
  ∃ (j : J) (a : B → Q), e = fun x => P.edge j x ∨ P.tag j x ≠ a (P.block x)
def single (P : Test V B J Q) (S : SetOf V) :=
  ∀ x y, S x → S y → P.block x = P.block y → x = y
def works (P : Test V B J Q) (S : SetOf V) :=
  ∀ j, (∃ x, S x ∧ P.edge j x) ∨
    ∃ x y, S x ∧ S y ∧ P.block x = P.block y ∧ P.tag j x ≠ P.tag j y

theorem test : hits (pad P) S ↔ works P S := by
  classical
  constructor
  · intro h j
    let a : B → Q := fun b => if g : ∃ x, S x ∧ P.block x = b then
      P.tag j (Classical.choose g) else P.default
    obtain ⟨x,m,e⟩ := h _ ⟨j,a,rfl⟩
    rcases e with u|n
    · exact .inl ⟨x,m,u⟩
    have g : ∃ y, S y ∧ P.block y = P.block x := ⟨x,m,rfl⟩
    have q := Classical.choose_spec g
    refine .inr ⟨x,_,m,q.1,q.2.symm,?_⟩
    simpa [a,g] using n
  · rintro h _ ⟨j,a,rfl⟩
    rcases h j with ⟨x,m,e⟩|⟨x,y,m,n,b,p⟩
    · exact ⟨x,m,.inl e⟩
    by_cases t : P.tag j x = a (P.block x)
    · exact ⟨y,n,.inr (fun q => p (by rw [t,q,b]))⟩
    exact ⟨x,m,.inr t⟩

theorem short (m : minimal (pad P) S) (n : ¬single P S) : small S := by
  obtain ⟨x,y,a,b,d,ne⟩ : ∃ x y, S x ∧ S y ∧ P.block x = P.block y ∧ x ≠ y := by
    apply Classical.byContradiction
    intro h
    exact n (fun x y a b e => Classical.byContradiction fun q => h ⟨x,y,a,b,e,q⟩)
  have h := test.mp m.1
  have aux : ∃ u v, S u ∧ S v ∧
      ∀ j, P.tag j x = P.tag j y →
        P.edge j u ∨ (P.block u = P.block v ∧ P.tag j u ≠ P.tag j v) := by
    by_cases w : ∃ j, P.tag j x = P.tag j y
    · obtain ⟨j,t⟩ := w
      rcases h j with ⟨u,p,e⟩|⟨u,v,p,q,r,l⟩
      · exact ⟨u,u,p,p,fun i s => .inl (P.separate x y j i d ne t s ▸ e)⟩
      · refine ⟨u,v,p,q,fun i s => .inr ⟨r,?_⟩⟩
        rw [P.separate x y i j d ne s t]
        exact l
    · exact ⟨x,y,a,b,fun i s => (w ⟨i,s⟩).elim⟩
  obtain ⟨u,v,r,s,p⟩ := aux
  refine ⟨[x,y,u,v],by simp,m.2 (fun z => z ∈ [x,y,u,v]) ?_ (test.mpr ?_)⟩
  · intro z g; simp at g; rcases g with rfl|rfl|rfl|rfl <;> assumption
  · intro j
    by_cases q : P.tag j x = P.tag j y
    · rcases p j q with e|l
      · exact .inl ⟨u,by simp,e⟩
      · exact .inr ⟨u,v,by simp,by simp,l⟩
    exact .inr ⟨x,y,by simp,by simp,d,q⟩

def valid (P : Test V B J Q) (S : SetOf V) :=
  single P S ∧ ∀ j, ∃ x, S x ∧ P.edge j x

theorem hitSingle (a : single P S) (h : hits (pad P) S) : valid P S := by
  refine ⟨a,fun j => ?_⟩
  rcases test.mp h j with m|⟨x,y,m,n,b,p⟩
  · exact m
  exact (p (congrArg _ (a x y m n b))).elim

theorem selector (a : valid P S) : minimal (pad P) S := by
  refine ⟨test.mpr (fun j => .inl (a.2 j)),?_⟩
  intro U s h x m
  obtain ⟨j,p⟩ := P.covers (P.block x)
  obtain ⟨y,t,g⟩ := (hitSingle (fun i k u v => a.1 i k (s _ u) (s _ v)) h).2 j
  exact a.1 y x (s _ t) m ((p y).mp g) ▸ t

theorem large (a : valid P S) (many : ∀ L : List B, L.length ≤ 4 → ∃ b, b ∉ L) :
    ¬small S := by
  rintro ⟨L,n,g⟩
  obtain ⟨b,u⟩ := many (L.map P.block) (by simpa using n)
  obtain ⟨j,q⟩ := P.covers b
  obtain ⟨x,m,h⟩ := a.2 j
  exact u (List.mem_map.mpr ⟨x,g x m,(q x).mp h⟩)

theorem reduction (P : Test V B J Q) (many : ∀ L : List B, L.length ≤ 4 → ∃ b, b ∉ L)
    (D : List V) (all : ∀ x, x ∈ D) :
    (∃ S, valid P S) ↔ ∃ U, minimal (listSmall (pad P)) U ∧ ¬pad P U := by
  rw [←cutoff _ D all]
  constructor
  · rintro ⟨S,h⟩
    exact ⟨S,selector h,large h many⟩
  · rintro ⟨S,h,n⟩
    exact ⟨S,hitSingle (Classical.byContradiction fun q => n (short h q)) h.1⟩
end SelectorPadding
