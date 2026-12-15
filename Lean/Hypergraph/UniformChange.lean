import BlockTools
import NetDelta

/- Rank-independent simplex support. A witness for an r-edge e is a
   vertex z outside e with all r-subsets of e+z in the current edge set. -/
namespace UniformChange
open DeltaFamily Cone BlockTools
variable {V : Type} {r k : Nat} {S T E A : SetOf V} {x : V} {H : Family V}

def size (r : Nat) (S : SetOf V) := Many r S ∧ ¬ Many (r+1) S

theorem rigid (h : size r S) (m : size r T) (s : sub S T) : S = T := by
  apply antisym s
  intro z v
  apply Classical.byContradiction
  intro n
  exact m.2 (mono (fun _ p => p.elim (fun e => e.symm ▸ v) (s _)) (addOne z h.1 n))

theorem remove (m : Many (r+1) S) (x : V) : Many r (drop S x) := by
  classical
  obtain ⟨f,p,i⟩ := m
  let g (a : Fin r) := if f a.succ = x then f 0 else f a.succ
  refine ⟨g,?_,?_⟩
  · intro a
    unfold g
    split
    next h => exact ⟨p _,fun e => Fin.succ_ne_zero a (i _ _ (h.trans e.symm))⟩
    next h => exact ⟨p _,h⟩
  · intro a b e
    unfold g at e
    split at e <;> split at e
    · rename_i u v
      exact Fin.succ_inj.mp (i _ _ (u.trans v.symm))
    · exact (Fin.succ_ne_zero b (i _ _ e.symm)).elim
    · exact (Fin.succ_ne_zero a (i _ _ e)).elim
    exact Fin.succ_inj.mp (i _ _ e)

theorem reduce (m : size (r+1) S) (a : S x) : size r (drop S x) := by
  refine ⟨remove m.1 _,fun h => m.2 ?_⟩
  exact mono (fun _ p => p.elim (fun e => e.symm ▸ a) And.left)
    (addOne x h (fun t => t.2 rfl))

theorem inside (s : size r S) (l : sub S T) (m : Many k (fun x => T x ∧ ¬S x)) :
    Many (k+r) T := by
  induction r generalizing S T with
  | zero => exact mono (fun _ p => p.1) m
  | succ r ih =>
    obtain ⟨f,p,_⟩ := s.1
    let x := f 0
    have a : S x := p _
    have b := ih (reduce s a) (T:=drop T x) (fun y z => ⟨l _ z.1,z.2⟩)
      (mono (fun y h => ⟨⟨h.1,fun e => h.2 (e.symm ▸ a)⟩,fun t => h.2 t.1⟩) m)
    exact mono (fun _ q => q.elim (fun e => e.symm ▸ l x a) And.left)
      (addOne x b (fun h => h.2 rfl))

theorem outside (s : size r S) (m : Many (k+r) T) :
    Many k (fun x => T x ∧ ¬S x) := by
  induction r generalizing S T with
  | zero =>
    apply mono _ m
    intro x t
    exact ⟨t,fun u => s.2 ⟨fun _ => x,fun _ => u,fun a b _ => Fin.ext (by omega)⟩⟩
  | succ r ih =>
    obtain ⟨f,p,_⟩ := s.1
    let x := f 0
    have a : S x := p _
    have b := ih (reduce s a) (remove m x)
    exact mono (fun _ q => ⟨q.1.1,fun h => q.2 ⟨h,q.1.2⟩⟩) b

def clique (r : Nat) (H : Family V) : Family V :=
  fun S => ∀ A, size r A → sub A S → H A
def witness (r : Nat) (H : Family V) (S : SetOf V) (x : V) :=
  ¬S x ∧ clique r H (put S x)
def good (r k : Nat) (H X : Family V) :=
  ∀ A, X A → size r A ∧ H A ∧ Many k (witness r X A)
def level (r : Nat) (H : Family V) (k : Nat) (S : SetOf V) :=
  ∃ X, X S ∧ good r k H X
def before (H : Family V) (E : SetOf V) : Family V := fun S => H S ∧ S ≠ E

theorem pre (s : size r E) : clique r (before H E) = old (clique r H) E := by
  funext Z
  apply propext
  constructor
  · intro c
    exact ⟨fun A a u => (c A a u).1,fun w => (c E s w).2 rfl⟩
  · intro h A a u
    exact ⟨h.1 _ a u,fun e => h.2 (e ▸ u)⟩

theorem extend (c : clique r H S) {D : List V} (dom : ∀ x, x ∈ D) :
    ∃ T, maximal (clique r H) T ∧ sub S T := by
  exact ⟨_,NetDelta.complete
    (show hereditary (clique r H) from fun _ _ l m A a u => m _ a (comp u l)) dom c⟩

structure Single (r : Nat) (H : Family V) (E T : SetOf V) : Prop where
  unique : ∀ A, birth (clique r H) E A → A = T
  none : ∀ S, ¬loss (clique r H) E S

theorem capture {D : List V} (dom : ∀ x, x ∈ D) (h : Single r H E T)
    (p : clique r H S) (u : sub E S) : sub S T := by
  obtain ⟨B,m,q⟩ := extend p dom
  exact h.unique _ (birthIff.mpr ⟨m,comp u q⟩) ▸ q

theorem shield (h : Single r H E T) (m : maximal (clique r H) T)
    (e : sub E T) (a : E x) (w : Many (k+r) T) :
    ∃ B, clique r (before H E) B ∧ sub (drop T x) B ∧ Many (k+r) B := by
  have n : ¬maximal (old (clique r H) E) (drop T x) := by
    intro b
    exact h.none _ ⟨b,fun q => (q.2 _ m.1 (fun _ l => l.1) x (e x a)).2 rfl⟩
  have g : old (clique r H) E (drop T x) :=
    ⟨fun Z s u => m.1 _ s (fun _ p => (u _ p).1),fun t => (t _ a).2 rfl⟩
  have t : ∃ B, old (clique r H) E B ∧ sub (drop T x) B ∧ ¬ sub B (drop T x) := by
    apply Classical.byContradiction
    intro no
    exact n ⟨g,fun B p l => Classical.byContradiction (fun u => no ⟨B,p,l,u⟩)⟩
  obtain ⟨B,b,s,l⟩ := t
  have z : ∃ y, B y ∧ ¬drop T x y := by
    apply Classical.byContradiction
    intro no
    exact l (fun y p => Classical.byContradiction (fun u => no ⟨y,p,u⟩))
  obtain ⟨y,p,q⟩ := z
  refine ⟨B,fun A j u => ⟨b.1 A j u,fun eq => b.2 (eq ▸ u)⟩,s,?_⟩
  cases d : k+r with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ v =>
    rw [d] at w
    exact mono (fun _ u => u.elim (fun eq => eq.symm ▸ p) (s _)) (addOne y (remove w x) q)

def covered (r k : Nat) (H : Family V) (A : SetOf V) :=
  size r A ∧ ∃ B, clique r H B ∧ sub A B ∧ Many (k+r) B

theorem safe (p : covered r k H A) :
    H A ∧ Many k (witness r (covered r k H) A) := by
  obtain ⟨s,B,b,u,w⟩ := p
  refine ⟨b A s u,mono ?_ (outside s w)⟩
  intro x l
  exact ⟨l.2,fun C c q => ⟨c,B,b,comp q
    (fun _ z => z.elim (u _) (fun d => d.symm ▸ l.1)),w⟩⟩

theorem freeze {D : List V} (dom : ∀ x, x ∈ D) (e : size r E)
    (h : Single r H E T) (n : A ≠ E) :
    level r H k A ↔ level r (before H E) k A := by
  constructor
  · rintro ⟨X,p,g⟩
    by_cases u : X E
    case neg =>
      exact ⟨X,p,fun C q => ⟨(g C q).1,⟨(g C q).2.1,fun eq => u (eq ▸ q)⟩,(g C q).2.2⟩⟩
    have whole : ∀ S, clique r X S → clique r H S := fun _ b B l i => (g _ (b B l i)).2.1
    have v : clique r H E := fun L j s => (rigid j e s).symm ▸ (g E u).2.1
    obtain ⟨Z,t,f⟩ := extend v dom
    obtain rfl := h.unique Z (birthIff.mpr ⟨t,f⟩)
    have w : Many (k+r) Z := by
      refine inside e f (mono ?_ (g E u).2.2)
      exact fun x l => ⟨capture dom h (whole _ l.2) (fun _ m => .inl m) x (.inr rfl),l.1⟩
    let Y : Family V := fun C => (X C ∧ C ≠ E) ∨ covered r k (before H E) C
    refine ⟨Y,.inl ⟨p,n⟩,?_⟩
    have add : ∀ C, covered r k (before H E) C →
        size r C ∧ before H E C ∧ Many k (witness r Y C) := by
      intro C m
      obtain ⟨b,a⟩ := safe m
      exact ⟨m.1,b,mono (fun _ l => ⟨l.1,fun _ j s => .inr (l.2 _ j s)⟩) a⟩
    rintro C (⟨l,d⟩|b)
    · obtain ⟨j,i,m⟩ := g C l
      by_cases c : sub C Z
      · have y : ∃ x, E x ∧ ¬C x := by
          apply Classical.byContradiction
          intro no
          exact d (rigid e j (fun x a => Classical.byContradiction fun v => no ⟨x,a,v⟩)).symm
        obtain ⟨x,a,z⟩ := y
        obtain ⟨B,b,s,o⟩ := shield h t f a w
        exact add C ⟨j,B,b,comp (fun y q => ⟨c y q,fun d => z (d ▸ q)⟩) s,o⟩
      refine ⟨j,⟨i,d⟩,mono ?_ m⟩
      intro x l
      refine ⟨l.1,fun B q s => .inl ⟨l.2 B q s,?_⟩⟩
      rintro rfl
      exact c (fun y a => capture dom h (whole _ l.2) s y (.inl a))
    · exact add _ b
  · rintro ⟨X,p,g⟩
    exact ⟨X,p,fun C q => ⟨(g C q).1,(g C q).2.1.1,(g C q).2.2⟩⟩
end UniformChange
