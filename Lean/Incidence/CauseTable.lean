import Std

namespace CauseTable
variable {I : Type} {F : List I → Prop} {B S T : List I} {k : Nat}

def Pos (F : List I → Prop) :=
  ∀ ⦃X Y⦄, X ⊆ Y → F X → F Y

-- Lists are read by membership. Repetitions can never help a positive test.
def Enough (F : List I → Prop) (B : List I) (k : Nat) :=
  ∀ X, X ⊆ B → F X → ∃ Y : List I, Y ⊆ X ∧ Y.length ≤ k ∧ F Y

def Short (F : List I → Prop) (k : Nat) (X : List I) :=
  ∃ Y : List I, Y ⊆ X ∧ Y.length ≤ k ∧ F Y

def Minimal (F : List I → Prop) (Y : List I) :=
  F Y ∧ ∀ Z : List I, Z ⊆ Y → F Z → Y.length ≤ Z.length

theorem least (a : F S) : ∃ Y, Y ⊆ S ∧ Minimal F Y := by
  suffices ∀ n, ∀ T : List I, T.length ≤ n → F T → ∃ Y, Y ⊆ T ∧ Minimal F Y from
    this _ _ (Nat.le_refl _) a
  intro n
  induction n with
  | zero =>
    intro T h t
    exact ⟨T,fun _ b => b,t,fun _ _ _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ n ih =>
    intro T h t
    by_cases r : ∃ Z : List I, Z ⊆ T ∧ F Z ∧ Z.length < T.length
    · obtain ⟨Z,b,v,u⟩ := r
      obtain ⟨Y,d,e⟩ := ih Z (by omega) v
      exact ⟨Y,fun _ c => b (d c),e⟩
    · exact ⟨T,fun _ b => b,t,fun Z b v =>
        Nat.le_of_not_lt (fun u => r ⟨Z,b,v,u⟩)⟩

theorem width : Enough F B k ↔
    ∀ Y, Y ⊆ B → Minimal F Y → Y.length ≤ k := by
  constructor
  · intro e Y b m
    obtain ⟨Z,d,u,v⟩ := e _ b m.1
    exact Nat.le_trans (m.2 _ d v) u
  · intro h X b v
    obtain ⟨Z,d,m⟩ := least v
    exact ⟨Z,d,h Z (fun _ c => b (d c)) m,m.1⟩

theorem exact (p : Pos F) (e : Enough F B k) (b : S ⊆ B) :
    F S ↔ Short F k S :=
  ⟨e _ b,fun ⟨_,d,_,v⟩ => p d v⟩

theorem one (p : Pos F) (r : ∀ i, i ∈ T ↔ i ∈ B ∧ ¬F [i]) :
    Enough F B 1 ↔ F [] ∨ ¬ F T := by
  constructor
  · intro h
    by_cases a : F []
    · exact .inl a
    right
    intro v
    obtain ⟨Y,b,n,t⟩ := h T (fun i u => ((r i).mp u).1) v
    cases Y with
    | nil => exact a t
    | cons i l =>
      have q : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at n; omega)
      subst l
      exact ((r i).mp (b (by simp))).2 t
  · intro u X sub x
    rcases u with a|a
    · exact ⟨[],by simp,by simp,a⟩
    by_cases d : ∃ i, i ∈ X ∧ F [i]
    · obtain ⟨i,m,v⟩ := d
      exact ⟨[i],by simp [m],by simp,v⟩
    · exact False.elim (a (p (fun i m => (r i).mpr ⟨sub m,fun z => d ⟨i,m,z⟩⟩) x))

theorem pair (p : Pos F) (e : Enough F B 2)
    (i : I) (sub : i::S ⊆ B) :
    F (i::S) ↔ F S ∨ F [i] ∨ ∃ j, j ∈ S ∧ F [i,j] := by
  constructor
  · intro h
    obtain ⟨Y,b,n,v⟩ := e _ sub h
    by_cases old : Y ⊆ S
    · exact .inl (p old v)
    have only : ∀ x, x ∈ Y → x = i ∨ x ∈ S :=
      fun _ m => List.mem_cons.mp (b m)
    match Y with
    | [] => exact .inl (p (by simp) v)
    | [x] =>
      rcases only x (by simp) with rfl|m
      · exact .inr (.inl v)
      · exact .inl (p (by simp [m]) v)
    | [x,y] =>
      have a := only x (by simp)
      have c := only y (by simp)
      rcases a with rfl|u <;> rcases c with rfl|w
      · exact .inr (.inl (p (by simp) v))
      · exact .inr (.inr ⟨y,w,v⟩)
      · exact .inr (.inr ⟨x,u,p (by simp) v⟩)
      · exact .inl (p (by simp [u,w]) v)
    | _::_::_::_ => simp at n
  · rintro (h|h|⟨j,m,h⟩)
    · exact p (by simp) h
    · exact p (by simp) h
    · exact p (by simp [m]) h

end CauseTable
