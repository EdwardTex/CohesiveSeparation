import PrefixEnum
import SignedMax

namespace LocalRules
open DeltaFamily PrefixEnum
variable {V : Type} {P : Family V} {E S T : SetOf V} {x : V}

theorem skip (p : P S) (m : localNode P S x T) (n : ¬T x) : T = S := by
  have s : sub T S := fun z h => (m.1.2 _ h).resolve_right (fun e => n (e ▸ h))
  exact antisym s (m.2 S ⟨p,fun _ u => .inl u⟩ s)

/-- Local generation in a link uses the same generator on the union.
    The generated solution must retain all mandatory vertices. -/
theorem mandatory (m : localNode (residual P E) S x T) :
    localNode P (union S E) x (union T E) := by
  refine ⟨⟨m.1.1.2,?_⟩,?_⟩
  · rintro z (t|e)
    · exact (m.1.2 _ t).imp_left Or.inl
    · exact .inl (.inr e)
  intro A h s
  let B := fun z => A z ∧ ¬E z
  have eq : union B E = A := by
    apply antisym
    · exact fun z w => w.elim And.left (fun t => s _ (.inr t))
    · intro z a
      by_cases e : E z
      · exact .inr e
      exact .inl ⟨a,e⟩
  have t : sub B T := by
    apply m.2 B
    · exact ⟨⟨fun _ u => u.2,eq.symm ▸ h.1⟩,fun z u =>
        (h.2 z u.1).imp_left (fun v => v.resolve_right u.2)⟩
    · exact fun z u => ⟨s _ (.inl u),m.1.1.1 z u⟩
  intro z a
  by_cases e : E z
  · exact .inr e
  exact .inl (t z ⟨a,e⟩)

section Signed
open scoped Classical
open Layers Flat SignCover
variable {G s : Rel V} {f g : V → Bool}

def signedSet (G s : Rel V) (S : SetOf V) (x : V) (f : V → Bool) (b : Bool) : SetOf V :=
  fun z => z = x ∨ (S z ∧ z ≠ x ∧ G x z = true ∧ f z = (b ^^ s x z))

theorem align (a : Consistent s S f) (h : Consistent s T g) :
    ∃ w, Consistent s T w ∧ ∀ z, S z → T z → f z = w z := by
  by_cases e : ∃ y, S y ∧ T y
  · obtain ⟨y,p,q⟩ := e
    obtain ⟨w,c,t⟩ : ∃ w, Consistent s T w ∧ f y = w y := by
      by_cases d : f y = g y
      · exact ⟨g,h,d⟩
      · exact ⟨_,switchTag h,by
          change f y = !(g y)
          cases i : f y <;> cases j : g y <;> simp_all⟩
    refine ⟨w,c,fun z l r => ?_⟩
    by_cases n : y = z
    · exact n ▸ t
    rw [a y p z l n,c y q z r n,t]
  · exact ⟨g,h,fun z p q => (e ⟨z,p,q⟩).elim⟩

theorem signed (a : Sym G) (b : Sym s) (cl : IsClique G S) (c : Consistent s S f)
    (m : localNode (BalancedClique G s) S x T) :
    T = S ∨ ∃ t, T = signedSet G s S x f t := by
  by_cases n : T x
  case neg => exact .inl (skip ⟨cl,f,c⟩ m n)
  obtain ⟨g,h⟩ := m.1.1.2
  obtain ⟨w,r,d⟩ := align c h
  let A := signedSet G s S x f (w x)
  have u : sub T A := by
    intro z p
    by_cases e : z = x
    · exact .inl e
    have l := (m.1.2 z p).resolve_right e
    exact .inr ⟨l,e,m.1.1.1 x n z p (Ne.symm e),(d z l p).trans (r x n z p (Ne.symm e))⟩
  refine .inr ⟨w x,antisym u (m.2 A ⟨⟨?_,?_,?_⟩,?_⟩ u)⟩
  · rintro z (rfl|⟨p,e,q,t⟩) y (rfl|⟨l,i,j,k⟩) ne
    · exact (ne rfl).elim
    · exact j
    · exact (a _ _).trans q
    · exact cl _ p _ l ne
  · exact fun y => if y = x then w x else f y
  · rintro z (rfl|⟨p,e,q,t⟩) y (rfl|⟨l,i,j,k⟩) ne
    · exact (ne rfl).elim
    · simp [i,k]
    · simp [e,t,b z y]
    · simp [e,i,c _ p _ l ne]
  · exact fun z h => h.symm.imp_left And.left
end Signed

section Ordered
variable {A : V → V → Prop}
def tournament (A : V → V → Prop) (S : SetOf V) :=
  (∀ a, S a → ∀ b, S b → a ≠ b → A a b ∨ A b a) ∧
  (∀ a, S a → ∀ b, S b → ∀ c, S c → A a b → A b c → A a c)
def initial (A : V → V → Prop) : Option V → SetOf V
  | none => fun _ => False
  | some w => fun y => y = w ∨ A y w

def slot (A : V → V → Prop) (S : SetOf V) (x : V) (w : Option V) : SetOf V :=
  fun z => z = x ∨ S z ∧ ((initial A w z ∧ A z x) ∨ (¬initial A w z ∧ A x z))

theorem last (D : List V) (p : tournament A T) (R : SetOf V) (s : sub R T) :
    (∀ a ∈ D, ¬ R a) ∨
      ∃ w, R w ∧ ∀ z ∈ D, R z → z = w ∨ A z w := by
  induction D with
  | nil => exact .inl (by simp)
  | cons a D ih =>
    by_cases h : R a
    · right
      rcases ih with n|⟨w,u,r⟩
      · refine ⟨a,h,?_⟩
        intro z m t
        exact .inl ((List.mem_cons.mp m).resolve_right (fun g => n z g t))
      · by_cases e : a = w ∨ A a w
        · refine ⟨w,u,fun z m t => ?_⟩
          rcases List.mem_cons.mp m with rfl|b
          · exact e
          · exact r _ b t
        · have wa := (p.1 _ (s a h) _ (s w u) (fun eq => e (.inl eq))).resolve_left
            (fun t => e (.inr t))
          refine ⟨a,h,fun z m t => ?_⟩
          rcases List.mem_cons.mp m with g|b
          · exact .inl g
          rcases r z b t with rfl|g
          · exact .inr wa
          · exact .inr (p.2 _ (s _ t) _ (s _ u) _ (s _ h) g wa)
    · rcases ih with n|⟨w,u,r⟩
      · exact .inl (by simp [h]; exact n)
      · exact .inr ⟨w,u,fun z m t => r _ ((List.mem_cons.mp m).resolve_left
          (fun eq => h (eq ▸ t))) t⟩

theorem slotFeasible (asym : ∀ i j, A i j → ¬A j i)
    (s : tournament A S) {w : Option V} (u : ∀ i, w = some i → S i) :
    tournament A (slot A S x w) := by
  have down : ∀ a, S a → ∀ b, S b → A a b → initial A w b → initial A w a := by
    intro a f b g t
    cases w with
    | none => exact False.elim
    | some i =>
      rintro (rfl|l)
      · exact .inr t
      · exact .inr (s.2 _ f _ g _ (u i rfl) t l)
  constructor
  · rintro a (rfl|⟨b,c⟩) z (rfl|⟨f,g⟩) n
    · exact (n rfl).elim
    · exact g.symm.imp And.right And.right
    · exact c.imp And.right And.right
    · exact s.1 _ b _ f n
  · rintro a ha b hb c hc ab bc
    by_cases i : a = x
    · subst a
      have j : b ≠ x := by rintro rfl; exact asym _ _ ab ab
      have k : c ≠ x := by rintro rfl; exact asym _ _ ab bc
      obtain ⟨f,g⟩ := hb.resolve_left j
      obtain ⟨l,r⟩ := hc.resolve_left k
      exact (r.resolve_left (fun t => (g.resolve_left
        (fun y => asym _ _ ab y.2)).1 (down _ f _ l bc t.1))).2
    by_cases j : b = x
    · subst b
      have k : c ≠ x := by rintro rfl; exact asym _ _ bc bc
      obtain ⟨f,g⟩ := ha.resolve_left i
      obtain ⟨l,r⟩ := hc.resolve_left k
      have ne : a ≠ c := by rintro rfl; exact asym _ _ ab bc
      exact (s.1 _ f _ l ne).resolve_right (fun ca =>
        (r.resolve_left (fun t => asym _ _ bc t.2)).1
          (down _ l _ f ca (g.resolve_right (fun t => asym _ _ ab t.2)).1))
    by_cases k : c = x
    · subst c
      obtain ⟨f,g⟩ := ha.resolve_left i
      obtain ⟨l,r⟩ := hb.resolve_left j
      exact (g.resolve_right (fun t => t.1
        (down _ f _ l ab (r.resolve_right (fun y => asym _ _ bc y.2)).1))).2
    exact s.2 _ (ha.resolve_left i).1 _ (hb.resolve_left j).1 _ (hc.resolve_left k).1 ab bc

theorem ordered (asym : ∀ i j, A i j → ¬A j i) (D : List V) (all : ∀ i, i ∈ D)
    (s : tournament A S) (m : localNode (tournament A) S x T) :
    T = S ∨ ∃ w, (∀ i, w = some i → S i) ∧ T = slot A S x w := by
  by_cases h : T x
  case neg => exact .inl (skip s m h)
  right
  have p := m.1.1
  obtain ⟨w,u,d⟩ : ∃ w, (∀ i, w = some i → S i) ∧ ∀ z, T z → (initial A w z ↔ A z x) := by
    rcases last D p (fun i => T i ∧ A i x) (fun _ q => q.1) with n|⟨a,⟨t,b⟩,q⟩
    · exact ⟨none,by simp,fun z l => ⟨False.elim,fun g => n z (all z) ⟨l,g⟩⟩⟩
    · have ne : a ≠ x := by rintro rfl; exact asym _ _ b b
      refine ⟨some a,by simp [(m.1.2 a t).resolve_right ne],fun z l => ⟨?_,?_⟩⟩
      · rintro (rfl|v)
        · exact b
        · exact p.2 z l _ t _ h v b
      · exact fun v => q _ (all z) ⟨l,v⟩
  have inside : sub T (slot A S x w) := by
    intro z t
    by_cases e : z = x
    · exact .inl e
    refine .inr ⟨(m.1.2 z t).resolve_right e,?_⟩
    rcases p.1 z t x h e with a|a
    · exact .inl ⟨(d z t).mpr a,a⟩
    · exact .inr ⟨fun g => asym _ _ a ((d z t).mp g),a⟩
  refine ⟨w,u,antisym inside (m.2 _
    ⟨slotFeasible asym s u,fun z l => l.symm.imp_left And.left⟩ inside)⟩
end Ordered
end LocalRules
