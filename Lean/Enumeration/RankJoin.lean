import NetRoute

/- Both halves of a join are feasible. A small obstruction involving both
   halves consumes at least one slot on each side. -/
namespace RankJoin
open DeltaFamily NetDelta LinkWalk
variable {V I : Type} {P : Family V} {A B X Y S T J : SetOf V}
  {D : List V} {r : Nat}

def pts (L : List V) : SetOf V := fun x => x ∈ L

def rank (P : Family V) (r : Nat) :=
  ∀ S, ¬P S → ∃ L : List V, L.length ≤ r ∧ sub (pts L) S ∧ ¬P (pts L)

def shore (P : Family V) (A J X : SetOf V) :=
  inside (fun C => P (union C J)) A X

theorem swap (S T : SetOf V) : union S T = union T S :=
  funext fun _ => propext or_comm

theorem shrink (h : hereditary P) (w : rank P (r+1)) (a : P S)
    (n : ¬P (union S A)) :
    ∃ L : List V, L.length ≤ r ∧ sub (pts L) S ∧ ¬P (union (pts L) A) := by
  classical
  obtain ⟨L,b,i,k⟩ := w _ n
  let M := L.filter (fun x => decide (S x))
  have q : sub (pts M) S := by
    intro x t
    exact of_decide_eq_true (List.mem_filter.mp t).2
  have ne : M ≠ L := by
    intro e
    -- At least one point is outside S if S is feasible.
    exact k (h _ _ (e ▸ q) a)
  have z := List.length_filter_le (fun x => decide (S x)) L
  have d : M.length ≠ L.length := fun e => ne (List.filter_sublist.eq_of_length e)
  change M.length ≤ L.length at z
  refine ⟨M,by omega,q,fun p => k (h _ _ ?_ p)⟩
  intro x t
  rcases i x t with u|u
  · exact .inl (List.mem_filter.mpr ⟨t,decide_eq_true u⟩)
  exact .inr u

theorem extend (h : hereditary P) (all : ∀ v, v ∈ D)
    (p : P (union S J)) (s : sub S A) :
    ∃ X, shore P A J X ∧ sub S X := by
  have g : hereditary (fun C => P (union C J) ∧ sub C A) :=
    fun _ _ u t => ⟨h _ _ (fun x a => a.imp_left (u x)) t.1,comp u t.2⟩
  exact ⟨_,NetDelta.complete g all ⟨p,s⟩⟩

theorem lift (h : hereditary P) (all : ∀ v, v ∈ D)
    (m : shore P A J X) : ∃ U, maximal P U ∧ X = meet U A := by
  obtain ⟨t,b⟩ := NetDelta.complete h all m.1.1
  exact ⟨_,t,antisym (fun x u => ⟨b x (.inl u),m.1.2 x u⟩)
    (m.2 _ ⟨h _ _ (fun x a => a.elim And.left (fun z => b x (.inr z))) t.1,
    fun _ a => a.2⟩ (fun x a => ⟨b x (.inl a),m.1.2 x a⟩))⟩

theorem grow (m : shore P A J X) (s : sub J Y) (a : P (union X Y)) :
    hereditary P → shore P A Y X := by
  intro h
  exact ⟨⟨a,m.1.2⟩,fun U p => m.2 _ ⟨h _ _ (fun x b => b.imp_right (s x)) p.1,p.2⟩⟩

theorem join (h : hereditary P) (a : shore P A Y X) (b : shore P B X Y) :
    inside P (union A B) (union X Y) := by
  refine ⟨⟨a.1.1,fun x p => p.imp (a.1.2 x) (b.1.2 x)⟩,?_⟩
  intro U p s x u
  rcases p.2 x u with i|i
  · exact .inl (a.2 (meet U A)
      ⟨h _ _ (fun v t => t.elim And.left (fun z => s v (.inr z))) p.1,
      fun _ t => t.2⟩ (fun v t => ⟨s v (.inl t),a.1.2 v t⟩) x ⟨u,i⟩)
  exact .inr (b.2 (meet U B)
    ⟨h _ _ (fun v t => t.elim And.left (fun z => s v (.inl z))) p.1,
    fun _ t => t.2⟩ (fun v t => ⟨s v (.inr t),b.1.2 v t⟩) x ⟨u,i⟩)

theorem normalize (h : hereditary P) (all : ∀ v, v ∈ D)
    (m : shore P A J X) (s : sub J B) :
    ∃ Y, sub J Y ∧ shore P B X Y ∧ shore P A Y X ∧
      inside P (union A B) (union X Y) := by
  have p : P (union X J) := m.1.1
  rw [swap] at p
  obtain ⟨Y,b,i⟩ := extend h all p s
  have y : P (union Y X) := b.1.1
  rw [swap] at y
  have a := grow m i y h
  exact ⟨_,i,b,a,join h a b⟩

def covers (J : SetOf V) (K : I → SetOf V) (r : Nat) :=
  (∀ i, sub (K i) J) ∧
  ∀ L : List V, L.length ≤ r → sub (pts L) J → ∃ i, sub (pts L) (K i)

theorem split (h : hereditary P) (w : rank P (r+1))
    (all : ∀ v, v ∈ D) (m : shore P A J X)
    {K : I → SetOf V} (g : covers J K r) :
    ∃ F : I → SetOf V, (∀ i, shore P A (K i) (F i) ∧ sub X (F i)) ∧
      X = fun x => ∀ i, F i x := by
  classical
  have ex (i) := extend h all
    (h (union X (K i)) _ (fun v p => p.imp_right (g.1 i v)) m.1.1) m.1.2
  let F := fun i => Classical.choose (ex i)
  have t : ∀ i, shore P A (K i) (F i) ∧ sub X (F i) := fun i => Classical.choose_spec (ex i)
  refine ⟨F,t,antisym (fun v p i => (t i).2 v p) ?_⟩
  intro x u
  change ∀ i, F i x at u
  obtain ⟨i,_⟩ := g.2 [] (Nat.zero_le r) (by simp [sub,pts])
  have b : sub (put X x) A := by
    rintro v (p|rfl)
    · exact m.1.2 v p
    exact (t i).1.1.2 _ (u i)
  apply Classical.byContradiction
  intro no
  have n : ¬P (union J (put X x)) := by
    rw [swap]
    exact fun q => no (m.2 _ ⟨q,b⟩ (fun _ v => .inl v) _ (.inr rfl))
  obtain ⟨L,c,d,k⟩ := shrink h w (h J _ (fun _ p => .inr p) m.1.1) n
  obtain ⟨j,z⟩ := g.2 L c d
  apply k
  apply h _ _ _ (t j).1.1.1
  rintro v (p|p|rfl)
  · exact .inr (z _ p)
  · exact .inl ((t j).2 v p)
  exact .inl (u j)
end RankJoin
