import PrefixEnum

/- Exchange walk for hereditary families with large local lists.
   A step is a local maximal set containing x, followed by greedy completion. -/
namespace LinkWalk
open DeltaFamily PrefixEnum
variable {V : Type} {P : Family V} {S T U A B : SetOf V} {x : V} {D : List V}

def meet (A B : SetOf V) : SetOf V := fun v => A v ∧ B v

theorem trace (her : hereditary P) (l : localNode P S x A)
    (p : P U) (s : sub A U) : meet U (put S x) = A := by
  have t : sub A (meet U (put S x)) := fun v a => ⟨s v a,l.1.2 v a⟩
  exact antisym (l.2 _ ⟨her _ U (fun _ h => h.1) p,fun _ h => h.2⟩ t) t

theorem injective (her : hereditary P) (a : localNode P S x A)
    (b : localNode P S x B) (eq : greedy P D A = greedy P D B) : A = B := by
  obtain ⟨p,s,_⟩ := closure her D a.1.1
  obtain ⟨q,t,_⟩ := closure her D b.1.1
  rw [←trace her a p s,←trace her b q t,eq]

def Step (P : Family V) (D : List V) (S U : SetOf V) :=
  ∃ x A, ¬S x ∧ A x ∧ localNode P S x A ∧ U = greedy P D A

inductive Reach (P : Family V) (D : List V) (S : SetOf V) : SetOf V → Prop
  | here : Reach P D S S
  | more {A B} : Reach P D S A → Step P D A B → Reach P D S B

theorem complete (her : hereditary P) (all : ∀ v, v ∈ D) (p : P A) :
    maximal P (greedy P D A) := by
  obtain ⟨q,_,_,m⟩ := closure her D p
  exact ⟨q,fun B b s y a => m y (all y)
    (her _ B (fun z u => u.elim (s z) (fun e => e.symm ▸ a)) b)⟩

theorem advance (her : hereditary P) (all : ∀ v, v ∈ D)
    (p : P T) (t : T x) (n : ¬S x) :
    ∃ U, Step P D S U ∧ maximal P U ∧ sub (put (meet S T) x) U := by
  classical
  let L := D.filter (fun v => decide (put S x v))
  have mem : ∀ v, v ∈ L ↔ put S x v := by simp [L,all]
  let Z := put (meet S T) x
  have q : P Z := her _ T (fun _ h => h.elim And.right (fun e => e.symm ▸ t)) p
  obtain ⟨a,i,j,k⟩ := closure her L q
  have loc : localNode P S x (greedy P L Z) := by
    refine ⟨⟨a,?_⟩,?_⟩
    · exact fun y h => (j y h).elim (fun u => u.imp_left And.left) (mem y).mp
    · intro B b s y u
      exact k y ((mem y).mpr (b.2 _ u))
        (her _ B (fun z h => h.elim (s z) (fun e => e.symm ▸ u)) b.1)
  exact ⟨_,⟨x,_,n,i x (.inr rfl),loc,rfl⟩,complete her all a,
    comp i (closure her D a).2.1⟩

theorem reach (her : hereditary P) (all : ∀ v, v ∈ D) (s : maximal P S)
    (t : maximal P T) : Reach P D S T := by
  have loop : ∀ L : List V, ∃ U, Reach P D S U ∧ maximal P U ∧
      ∀ v ∈ L, T v → U v := by
    intro L
    induction L with
    | nil => exact ⟨_,.here,s,by simp⟩
    | cons v L ih =>
      obtain ⟨U,r,p,h⟩ := ih
      by_cases c : T v → U v
      · exact ⟨U,r,p,fun w a => (List.mem_cons.mp a).elim (fun e => e.symm ▸ c) (h w)⟩
      have a : T v := Classical.byContradiction fun n => c (fun m => (n m).elim)
      obtain ⟨B,b,m,j⟩ := advance her all t.1 a (S:=U) (fun u => c fun _ => u)
      refine ⟨B,.more r b,m,?_⟩
      intro w e f
      exact j w ((List.mem_cons.mp e).symm.imp_left fun d => ⟨h w d f,f⟩)
  obtain ⟨U,r,p,h⟩ := loop D
  have u : sub T U := fun v => h v (all v)
  exact antisym u (t.2 U p.1 u) ▸ r
end LinkWalk
