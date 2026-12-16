import BiCoreBoundary
import BiTwo

namespace SparseStars
open DeltaFamily BiBoundary BiThreshold BiLoss ButterflyBlock Cone BlockTools
open TimeWire.Stream (two)
variable {R C : Type} {G H J : Mat R C} {x i : R} {y j : C}
  {L : SetOf R} {T : SetOf C}

def alone (H : Mat R C) (x : R) := ∀ i, sub (H x) (H i) → i = x

theorem stop {a : Nat} (post : Many a (H x)) (pre : ¬ Many a (G x))
    (ice : ¬ changed G H a 2) : alone H x := by
  intro i cover
  apply Classical.byContradiction
  intro ne
  apply ice
  let A := fun z => z = x ∨ z = i
  refine ⟨A,H x,⟨?_,?_⟩,?_⟩
  · rintro z (rfl|rfl)
    · exact mono (fun _ h => ⟨h,h⟩) post
    · exact mono (fun j h => ⟨h,cover j h⟩) post
  · intro j h
    exact two (e:=i) (f:=x) ⟨.inr rfl, cover _ h⟩ ⟨.inl rfl,h⟩ ne
  rintro ⟨U,V,q,l,_⟩
  exact pre (mono (fun _ h => h.2) (q.1 x (l x (.inl rfl))))

theorem star (a : alone H x) :
    closed H (fun i => i = x) (H x) := by
  constructor
  · refine antisym ?_ a
    rintro _ rfl
    exact reflSub _
  exact antisym (by rintro j h i rfl; exact h) (fun _ h => h _ rfl)

theorem permanent (a : alone H x)
    (keep : ∀ A B, closed H A B → closed J A B) : H x = J x := by
  have h := (keep _ _ (star a)).2
  refine h.trans (antisym (fun _ q => q _ rfl) ?_)
  rintro j t i rfl
  exact t

theorem extreme (a : alone H x) (e : H x y) :
    born H x y (fun i => i = x) (H x) := ⟨star a,rfl,e⟩

def inside (x : R) (y : C) (L : SetOf R) (T : SetOf C) :=
  (∃ i, L i ∧ i ≠ x) ∧ (∃ j, T j ∧ j ≠ y)

theorem distinctStar (b : alone (BiLoss.flip H) y) (h : born H x y L T) (mid : inside x y L T) :
    L ≠ (fun i => i = x) ∧ L ≠ BiLoss.flip H y := by
  obtain ⟨⟨i,hi,ni⟩,⟨j,hj,nj⟩⟩ := mid
  constructor
  · intro e
    exact ni (show (fun a => a=x) i from e ▸ hi)
  · intro e
    exact nj (b j (fun z hz => edge (H:=H) h.1 (show L z from e.symm ▸ hz) hj))

theorem oneMiddle {U : SetOf R} {V : SetOf C}
    (a : alone H x) (b : alone (BiLoss.flip H) y)
    (f : few H x y) (l : born H x y L T) (r : born H x y U V)
    (u : inside x y L T) (v : inside x y U V) : L = U ∧ T = V := by
  have p := edge l.1 l.2.1 l.2.2
  have h := extreme a p
  have k := bottom p
  have n : (fun i => i = x) ≠ BiLoss.flip H y := by
    obtain ⟨i,hi,ne⟩ := u.1
    intro e
    have z : BiLoss.flip H y i := edge (H:=H) l.1 hi l.2.2
    exact ne (show (fun a => a = x) i from e.symm ▸ z)
  have le := distinctStar b l u
  have re := distinctStar b r v
  have eq : L = U := by
    rcases f _ _ _ _ ⟨_,l⟩ ⟨_,r⟩ ⟨_,h⟩ ⟨_,k⟩ with t|t|t|t|t|t
    · exact t
    · exact (le.1 t).elim
    · exact (le.2 t).elim
    · exact (re.1 t).elim
    · exact (re.2 t).elim
    · exact (n t).elim
  exact ⟨eq, l.1.2.trans ((congrArg _ eq).trans r.1.2.symm)⟩

theorem crosses (miss : ¬G x y) (h : G x j) :
    (∃ L T, born (add G x y) x y L T ∧ inside x y L T ∧ T j) ↔
      ∃ i, G i y ∧ G i j := by
  have nj : j ≠ y := by rintro rfl; contradiction
  constructor
  · rintro ⟨L,T,q,⟨⟨i,l,n⟩,_⟩,t⟩
    exact ⟨i,(edge q.1 l q.2.2).resolve_right (fun b => n b.1),
      (edge q.1 l t).resolve_right (fun b => n b.1)⟩
  rintro ⟨i,g,m⟩
  have ni : i ≠ x := by rintro rfl; contradiction
  have p : add G x y x y := .inr ⟨rfl,rfl⟩
  have q : add G x y i y := .inl g
  exact ⟨_,_,pairRow p q,⟨⟨i,fun _ z => z.2,ni⟩,
    ⟨j,⟨.inl h,.inl m⟩,nj⟩⟩,⟨.inl h,.inl m⟩⟩

end SparseStars
