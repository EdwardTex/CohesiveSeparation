import CoreForest

namespace ForestProbes
open TraceUnion CoreForest
variable {V : Type} {B U : Host V} {i j l : Nat}

def requires (B U : Host V) (i j : Nat) :=
  i < j ∧ ¬hit B (cut B U i) j

-- The missing cuts defining a principal ideal form an interval.
theorem interval (r : requires B U i j) (m : i ≤ l) (t : l < j) :
    requires B U l j := by
  refine ⟨t,fun h => r.2 (mono ?_ h)⟩
  rintro e (b|⟨u,s⟩)
  · exact Or.inl b
  refine Or.inr ⟨u,?_⟩
  intro v n
  obtain ⟨W,g,x⟩ := s v n
  exact ⟨W,fun w y => BlockTools.weaken m (g w y),x⟩

theorem nested (r : requires B U i j) (s : requires B U i l) (lt : j < l) :
    requires B U j l := interval s (Nat.le_of_lt r.1) lt

abbrev Word := Nat → Prop

variable {R T : Word}

theorem ideal (ok : allowed B U R) (r : requires B U i j) (h : R j) :
    R i := Classical.byContradiction (fun v => r.2 (ok.2 j h i r.1 v))

theorem transitive (base : sub B U) (a : requires B U i j) (b : requires B U j l) :
    requires B U i l := by
  refine ⟨Nat.lt_trans a.1 b.1,?_⟩
  intro h
  have upper : sub (cut B U i) U := fun e t => t.elim (base e) And.left
  have active := ideal (necessary B upper) b h
  exact a.2 active

structure Slice (B U : Host V) where
  yes : Word
  no : Word
  bound : Nat

variable {S : Slice B U}

def live (S : Slice B U) (R : Word) :=
  allowed B U R ∧ sub S.yes R ∧ ∀ i, R i → ¬S.no i ∧ i ≤ S.bound

theorem meet (r : live S R) (t : live S T) : live S (fun i => R i ∧ T i) := by
  refine ⟨⟨fun h => r.1.1 h.1,?_⟩,fun i m => ⟨r.2.1 i m,t.2.1 i m⟩,fun i m => r.2.2 i m.1⟩
  intro j y a l n
  by_cases h : R a
  · exact t.1.2 j y.2 a l (fun u => n ⟨h,u⟩)
  exact r.1.2 j y.1 a l h

-- Retain T above n, R below or at n. This walks down from R to T.
def mix (R T : Word) (n : Nat) : Word := fun i => T i ∨ (R i ∧ i ≤ n)

theorem splice (r : live S R) (t : live S T) (subR : sub T R) (n : Nat) :
    live S (mix R T n) := by
  refine ⟨⟨?_,?_⟩,fun i m => Or.inl (t.2.1 i m),?_⟩
  · exact fun h => h.elim t.1.1 (fun v => r.1.1 v.1)
  · intro j h i l g
    rcases h with p|⟨p,q⟩
    · exact t.1.2 j p i l (fun v => g (Or.inl v))
    exact r.1.2 j p i l (fun v => g (Or.inr ⟨v,by omega⟩))
  · intro i u
    exact r.2.2 i (u.elim (subR i) And.left)

variable {P : Word → Prop} {K : Word}

def same (K R T : Word) := ∀ i, K i → (R i ↔ T i)

def solves (S : Slice B U) (P : Word → Prop) (K : Word) :=
  ∀ R T, live S R → live S T → same K R T → (P R ↔ P T)

def essential (S : Slice B U) (P : Word → Prop) (i : Nat) :=
  ∃ R T, live S R ∧ live S T ∧ (∀ j, j ≠ i → (R j ↔ T j)) ∧ ¬(P R ↔ P T)

theorem walk (keep : sub (essential S P) K) (r : live S R) (t : live S T)
    (lo : sub T R) (eq : same K R T) : P R ↔ P T := by
  have path : ∀ n, P (mix R T n) ↔ P T := by
    intro n
    induction n with
    | zero =>
      have e : mix R T 0 = T := by
        funext i
        apply propext
        refine ⟨fun h => h.elim id ?_, Or.inl⟩
        rintro ⟨x,m⟩
        obtain rfl : i = 0 := by omega
        exact (r.1.1 x).elim
      rw [e]
    | succ n ih =>
      refine Iff.trans ?_ ih
      have agree : ∀ j, j ≠ n+1 → (mix R T (n+1) j ↔ mix R T n j) := by
        intro j d
        unfold mix
        rw [show (j ≤ n+1) = (j ≤ n) from propext (by omega)]
      apply Classical.byContradiction
      intro diff
      have use := keep (n+1) ⟨_,_,splice r t lo _,splice r t lo _,agree,diff⟩
      apply diff
      have e : mix R T (n+1) = mix R T n := by
        funext j
        apply propext
        by_cases b : j = n+1
        · subst j
          unfold mix
          rw [eq _ use]
          simp; exact fun h _ => h
        exact agree j b
      rw [e]
  have e : mix R T S.bound = R := by
    funext i
    exact propext ⟨fun h => h.elim (lo i) And.left,fun h => Or.inr ⟨h,(r.2.2 i h).2⟩⟩
  exact e ▸ path S.bound

theorem minimum : solves S P K ↔ sub (essential S P) K := by
  constructor
  · rintro h i ⟨R,T,r,t,d,n⟩
    apply Classical.byContradiction
    intro a
    exact n (h R T r t (fun j p => d j (fun e => a (e ▸ p))))
  · intro h R T r t e
    have l := walk h r (meet r t) (fun _ m => m.1)
      (fun j k => ⟨fun b => ⟨b,(e j k).mp b⟩,And.left⟩)
    have u := walk h t (meet r t) (fun _ m => m.2)
      (fun j k => ⟨fun b => ⟨(e j k).mpr b,b⟩,And.right⟩)
    exact l.trans u.symm

end ForestProbes
