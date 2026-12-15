import DeltaFamily
import SilentCore

/- Lower and upper support requirements. Sites are vertices for Core and
   edges for Truss. An option owns private sites and touches two seams. -/
namespace SignedRing
open DeltaFamily SilentCore
variable {V I O : Type}
abbrev Score (V : Type) := SetOf V → V → Nat
def meets (pos neg : Score V) (k r : Nat) : Family V :=
  fun S => ∀ x, S x → k ≤ pos S x ∧ neg S x ≤ r
def up (p : Score V) := ∀ A B, sub A B → ∀ x, p A x ≤ p B x
def forces (p : Score V) (k : Nat) (U : SetOf V) (x y : V) :=
  p (drop U y) x < k

theorem follow {p : Score V} {k : Nat} {U S : SetOf V} (h : up p) (s : sub S U)
    (low : ∀ x, S x → k ≤ p S x) {x y : V} (a : S x)
    (t : Path (forces p k U) x y) : S y := by
  induction t with
  | refl => exact a
  | @step i j _ edge ih =>
    apply Classical.byContradiction
    intro n
    have z := Nat.le_trans (low i ih) (h S (drop U j)
      (fun u m => ⟨s u m,fun e => n (e ▸ m)⟩) i)
    exact Nat.not_le.mpr edge z

structure Layout (V I O : Type) where
  slot : O → I
  next : I → I
  cycle : ∀ i j, Path (fun a b => next a = b) i j
  part : O → SetOf V
  seam : I → SetOf V
  mark : O → V
  inside : ∀ a, part a (mark a)
  unique : ∀ a b, part b (mark a) → a = b
  separate : ∀ i a, ¬seam i (mark a)
  port : I → V
  tip : ∀ i, seam i (port i)
  clash : O → O → Prop

namespace Layout
variable (D : Layout V I O)
def pack (a : O) := union (D.part a) (union (D.seam (D.slot a)) (D.seam (D.next (D.slot a))))
def wall : SetOf V := fun x => ∃ i, D.seam i x
def build (A : SetOf O) := union D.wall (fun x => ∃ a, A a ∧ D.part a x)
def safe (A : SetOf O) := ∀ a, A a → ∀ b, A b → ¬D.clash a b
def valid (A : SetOf O) := D.safe A ∧ ∀ i, ∃ a, A a ∧ D.slot a = i
def read (S : SetOf V) := fun a => S (D.mark a)

theorem undo (A : SetOf O) : D.read (D.build A) = A := by
  funext a
  apply propext
  constructor
  · rintro (⟨i,u⟩|⟨b,m,h⟩)
    · exact (D.separate i a u).elim
    · exact (D.unique a b h).symm ▸ m
  · exact fun t => .inr ⟨a,t,D.inside a⟩

/- The separating inequalities only inspect local neighborhoods.
   At a port with no outgoing option, at most one incoming pack is present. -/
structure Local (p n : Score V) (k r : Nat) : Prop where
  index : Nonempty I
  injective : ∀ {i j}, D.next i = D.next j → i = j
  mono : up p
  ant : up n
  partition : ∀ x, D.wall x ∨ ∃ a, D.part a x
  bare : ∀ x, D.wall x → p D.wall x < k
  pin : ∀ a x, D.part a x → ∀ y, D.pack a y →
    Path (forces p k (fun _ => True)) x y
  reject : ∀ a b, D.clash a b → ∃ x, union (D.pack a) (D.pack b) x ∧
    r < n (union (D.pack a) (D.pack b)) x
  same : ∀ a b, D.slot a = D.slot b → a ≠ b → D.clash a b
  guard : ∀ i a, D.next (D.slot a) = i →
    p (D.build (fun b => b = a ∨ (D.next (D.slot b) ≠ i ∧ D.slot b ≠ i))) (D.port i) < k
  inner : ∀ a x, D.part a x → k ≤ p (D.pack a) x
  joint : ∀ a b, D.next (D.slot a) = D.slot b → ∀ x, D.seam (D.slot b) x →
    k ≤ p (union (D.pack a) (D.pack b)) x
  prev : ∀ j, ∃ i, D.next i = j
  clean : ∀ A, D.safe A → ∀ x, D.build A x → n (D.build A) x ≤ r

theorem packSub {A : SetOf O} {a : O} (m : A a) : sub (D.pack a) (D.build A) := by
  rintro x (h|q|q)
  · exact .inr ⟨a,m,h⟩
  · exact .inl ⟨_,q⟩
  · exact .inl ⟨_,q⟩

variable {D} {p n : Score V} {k r : Nat} {S : SetOf V} {A : SetOf O}

theorem sound (l : D.Local p n k r) (m : meets p n k r S) (ne : ∃ x, S x) :
    D.valid (D.read S) ∧ S = D.build (D.read S) := by
  have all : ∀ a x, D.part a x → S x → sub (D.pack a) S := by
    intro a x hx sx y hy
    exact follow l.mono (fun _ _ => trivial) (fun z e => (m z e).1) sx (l.pin a x hx y hy)
  have take : ∀ a, D.read S a → sub (D.pack a) S :=
    fun a v => all a _ (D.inside a) v
  have usePart : ∀ a x, D.part a x → S x → D.read S a :=
    fun a x h t => all a x h t _ (.inl (D.inside a))
  have inc : sub S (D.build (D.read S)) := by
    intro x t
    rcases l.partition x with h|⟨a,h⟩
    · exact .inl h
    · exact .inr ⟨a,usePart _ _ h t,h⟩
  have seed : ∃ a, D.read S a := by
    apply Classical.byContradiction
    intro e
    have b : sub S D.wall := by
      intro x t
      rcases inc x t with h|⟨a,q,_⟩
      · exact h
      · exact (e ⟨a,q⟩).elim
    obtain ⟨x,t⟩ := ne
    exact Nat.not_le.mpr (l.bare x (b x t)) (Nat.le_trans (m x t).1 (l.mono _ _ b x))
  have ok : D.safe (D.read S) := by
    intro a h b t c
    obtain ⟨x,u,v⟩ := l.reject _ _ c
    have w : sub (union (D.pack a) (D.pack b)) S :=
      fun z g => g.elim (take a h z) (take b t z)
    exact Nat.not_le.mpr v (Nat.le_trans (l.ant _ _ w x) (m x (w _ u)).2)
  have total : ∀ i, ∃ a, D.read S a ∧ D.slot a = i := by
    obtain ⟨a,t⟩ := seed
    intro i
    generalize h : D.slot a = start
    have path := D.cycle start i
    induction path with
    | refl => exact ⟨a,t,h⟩
    | @step j u _ e ih =>
      obtain ⟨b,v,rfl⟩ := ih
      apply Classical.byContradiction
      intro no
      have bound : sub S (D.build (fun c => c = b ∨ (D.next (D.slot c) ≠ u ∧ D.slot c ≠ u))) := by
        intro x w
        rcases inc x w with g|⟨c,q,d⟩
        · exact .inl g
        refine .inr ⟨c,?_,d⟩
        by_cases eq : c = b
        · exact .inl eq
        refine .inr ⟨?_,fun s => no ⟨c,q,s⟩⟩
        intro h'
        have same : D.slot c = D.slot b := by
          apply Classical.byContradiction
          intro neq
          -- next is injective on the ring
          exact neq (l.injective (h'.trans e.symm))
        exact ok c q b v (l.same c b same eq)
      have y : S (D.port u) := take b v _ (.inr (.inr (e.symm ▸ D.tip u)))
      exact Nat.not_le.mpr (l.guard u b e)
        (Nat.le_trans (m _ y).1 (l.mono _ _ bound _))
  refine ⟨⟨ok,total⟩,antisym inc ?_⟩
  rintro x (⟨i,g⟩|⟨a,t,h⟩)
  · obtain ⟨a,t,rfl⟩ := total i
    exact take a t x (.inr (.inl g))
  · exact take a t x (.inl h)

theorem complete (l : D.Local p n k r) (h : D.valid A) : meets p n k r (D.build A) := by
  intro x m
  refine ⟨?_,l.clean _ h.1 _ m⟩
  rcases m with ⟨i,v⟩|⟨a,t,y⟩
  · obtain ⟨j,g⟩ := l.prev i
    obtain ⟨a,t,rfl⟩ := h.2 j
    obtain ⟨b,u,rfl⟩ := h.2 i
    exact Nat.le_trans (l.joint a b g x v) (l.mono _ _
      (fun z d => d.elim (D.packSub t z) (D.packSub u z)) x)
  · exact Nat.le_trans (l.inner a x y) (l.mono _ _ (D.packSub t) x)

theorem maximalIff (l : D.Local p n k r) (h : D.valid A) :
    maximal (meets p n k r) (D.build A) := by
  refine ⟨complete l h,?_⟩
  intro T g s
  have nz : ∃ x, T x := by
    obtain ⟨i⟩ := l.index
    exact ⟨_,s _ (.inl ⟨i,D.tip i⟩)⟩
  obtain ⟨v,e⟩ := sound l g nz
  rw [e]
  rintro x (u|⟨a,t,w⟩)
  · exact .inl u
  obtain ⟨b,d,q⟩ := h.2 (D.slot a)
  have z : D.read T b := s _ (.inr ⟨b,d,D.inside b⟩)
  have eq : b = a := Classical.byContradiction fun ne => v.1 b z a t (l.same _ _ q ne)
  exact .inr ⟨a,eq ▸ d,w⟩
end Layout
end SignedRing
