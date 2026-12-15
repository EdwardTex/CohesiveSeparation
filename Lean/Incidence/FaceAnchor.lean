import LocalFlag
import FaceProduct

/- Normalize the star of a physical edit, retaining even short maximal faces. -/
namespace FaceAnchor
open DeltaFamily FaceBranch FaceShadow FaceCount Mass Cone PartRigid
variable {V : Type} {P C : Family V} {E A X W : SetOf V} {D : List V}
  {G : V → V → Prop} {r s k : Nat}

def cut (P : Family V) (A : SetOf V) : Family V := fun X => P (union A X)

theorem restrict (h : hereditary P) : hereditary (cut P A) :=
  fun _ _ i t => h _ _ (fun x m => m.imp_right (i x)) t

theorem reduce (h : hereditary P) (e : sub A X) : cut P A X ↔ P X :=
  ⟨fun t => h _ _ (fun _ i => .inr i) t,
    fun t => h _ _ (fun x i => i.elim (e x) id) t⟩

theorem maximalIff (h : hereditary P) :
    maximal (cut P A) W ↔ maximal P W ∧ sub A W := by
  constructor
  · intro m
    have i : sub A W := fun x u => m.2 (union A W)
      (h _ _ (fun _ b => b.elim Or.inl id) m.1) (fun _ t => .inr t) x (.inl u)
    exact ⟨⟨(reduce h i).mp m.1,fun _ t j => m.2 _ ((reduce h (comp i j)).mpr t) j⟩,i⟩
  exact fun ⟨m,i⟩ => ⟨(reduce h i).mpr m.1,
    fun _ b j => m.2 _ ((reduce h (comp i j)).mp b) j⟩

theorem births (h : hereditary P) (e : sub E A) :
    birth (cut P A) E W ↔ birth P E W ∧ sub A W := by
  rw [birthIff,birthIff,maximalIff h]
  exact ⟨fun ⟨⟨m,i⟩,_⟩ => ⟨⟨m,comp e i⟩,i⟩,fun ⟨⟨m,i⟩,a⟩ => ⟨⟨m,a⟩,i⟩⟩

theorem preserve (h : hereditary P) (f : feasible D E r s k P) :
    feasible D E r s k (cut P E) := by
  obtain ⟨C,a,b,c⟩ := f
  exact ⟨C,a,fun W u => ⟨(b W u).1,(reduce h (b W u).1).mpr (b W u).2.1,(b W u).2.2⟩,c⟩

/-- Local pairwise compatibility becomes a global flag condition
    after anchoring. A feasible anchor also handles the empty face. -/
theorem flag (p : P A) (localP : localFlag P A) : ColorLayer.pairwise (cut P A) := by
  intro X h
  apply localP
  rintro x y (i|i) (j|j)
  · exact ⟨_,p,reflSub _,i,j⟩
  · obtain ⟨W,b,u,_⟩ := h _ _ j j
    exact ⟨_,b,fun _ a => .inl a,.inl i,.inr u⟩
  · obtain ⟨W,b,u,_⟩ := h _ _ i i
    exact ⟨_,b,fun _ a => .inl a,.inr u,.inl j⟩
  obtain ⟨W,b,u,v⟩ := h _ _ i j
  exact ⟨_,b,fun _ a => .inl a,.inr u,.inr v⟩

/-- Closure under filtering to any larger anchor suffices for the
    interface extraction, even if record deletion is not available. -/
theorem interface (h : hereditary P)
    (opt : ∀ v, feasible D E r s k (cut P (put E v)) →
      ∀ W, birth P E W → birth (cut P (put E v)) E W)
    (cap : top P D s) (d : Ground D) {v x : V} (e : E x)
    (g : ∀ W, C W → sub E W ∧ P W ∧ num D W = s)
    (rel : relative D E r k C)
    (left : ∃ W, C W ∧ W v) (right : ∃ W, C W ∧ ¬W v) :
    ∃ T, num D T = r ∧ ¬sub E T ∧ sub (drop E x) T ∧ (∃ W, C W ∧ sub T W) ∧
      ¬Many k (fun W => C W ∧ sub T W) := by
  apply port (v:=v) d e (fun W t => (g W t).1) rel
  intro a
  have f : feasible D E r s k (cut P (put E v)) := by
    refine ⟨fun W => C W ∧ W v,left,?_,a⟩
    rintro W ⟨c,i⟩
    obtain ⟨u,p,n⟩ := g W c
    exact ⟨u,(reduce h (fun _ b => b.elim (u _) (fun e => e.symm ▸ i))).mpr p,n⟩
  obtain ⟨W,c,n⟩ := right
  obtain ⟨u,p,m⟩ := g W c
  exact n (((births h (fun _ i => .inl i)).mp
    (opt v f W (birthIff.mpr ⟨cap _ p m,u⟩))).2 v (.inr rfl))

/-- Complete and transitive on a loopless oriented host. -/
def tour (G : V → V → Prop) (X : SetOf V) :=
  (∀ x y, X x → X y → x ≠ y → G x y ∨ G y x) ∧
  ∀ x y z, X x → X y → X z → G x y → G y z → G x z

theorem down : hereditary (tour G) :=
  fun _ _ e p => ⟨fun _ _ i j => p.1 _ _ (e _ i) (e _ j),
    fun _ _ _ i j l => p.2 _ _ _ (e _ i) (e _ j) (e _ l)⟩

def together (G : V → V → Prop) (A : SetOf V) (x y : V) :=
  ∃ W, tour G W ∧ sub A W ∧ W x ∧ W y

def trim (G : V → V → Prop) (A : SetOf V) (x y : V) :=
  G x y ∧ together G A x y

/-- Keep only arcs that can occur with the anchor. On the surviving
    vertex domain this represents its entire star as another digraph. -/
theorem physical (a : tour G A) :
    cut (tour G) A X ↔ (∀ x, X x → together G A x x) ∧ tour (trim G A) X := by
  constructor
  · intro b
    have t (x y) (i : X x) (j : X y) : together G A x y :=
      ⟨_,b,fun _ l => .inl l,.inr i,.inr j⟩
    refine ⟨fun x i => t x x i i,?_,?_⟩
    · intro x y i j ne
      exact (b.1 _ _ (.inr i) (.inr j) ne).imp
        (fun u => ⟨u,t _ _ i j⟩) (fun u => ⟨u,t _ _ j i⟩)
    intro x y z i j l u v
    exact ⟨b.2 _ _ _ (.inr i) (.inr j) (.inr l) u.1 v.1,t _ _ i l⟩
  rintro ⟨valid,b,c⟩
  have t (x y) (i : X x) (j : X y) : together G A x y := by
    by_cases e : x = y
    · subst y; exact valid _ i
    rcases b _ _ i j e with u|⟨_,W,p,m,l,n⟩
    · exact u.2
    exact ⟨_,p,m,n,l⟩
  have pair (x y) (i : union A X x) (j : union A X y) : together G A x y := by
    rcases i with u|u <;> rcases j with v|v
    · exact ⟨_,a,reflSub _,u,v⟩
    · obtain ⟨W,p,m,l,_⟩ := valid _ v
      exact ⟨_,p,m,m _ u,l⟩
    · obtain ⟨W,p,m,l,_⟩ := valid _ u
      exact ⟨_,p,m,l,m _ v⟩
    exact t x y u v
  constructor
  · intro x y i j
    obtain ⟨W,p,_,l,n⟩ := pair x y i j
    exact p.1 _ _ l n
  intro x y z i j l u v
  rcases i with m|m
  · obtain ⟨W,p,e,f,g⟩ := pair y z j l
    exact p.2 _ _ _ (e _ m) f g u v
  rcases j with n|n
  · obtain ⟨W,p,e,f,g⟩ := pair x z (.inr m) l
    exact p.2 _ _ _ f (e _ n) g u v
  rcases l with o|o
  · obtain ⟨W,p,e,f,g⟩ := t x y m n
    exact p.2 _ _ _ f g (e _ o) u v
  exact (c _ _ _ m n o ⟨u,t _ _ m n⟩ ⟨v,t _ _ n o⟩).1

end FaceAnchor
