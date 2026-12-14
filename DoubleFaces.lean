import DoubleCore
open Layers Flat CoreTruss Tight
open scoped Classical
namespace DoubleBirth
open Part
variable {m : Nat}
def right (i : Part) := i=x ∨ i=q ∨ i=O
def left (i : Part) := i=x ∨ i=q ∨ i=B ∨ i=w
def side (d : Bool) (v : Node m) := if d then right v.1 else left v.1
def tag (d : Bool) := if d then O else w

theorem cl (m : Nat) (d : Bool) : IsClique (graph 0) (side (m:=m) d) := by
  have t (a b : Part) : (if d then right a else left a) →
      (if d then right b else left b) → a ≠ b ∨ a=B → adj 0 a b = true := by
    cases d <;> cases a <;> cases b <;> unfold left right <;> decide +kernel
  intro i l j r ne
  apply Bool.and_eq_true_iff.mpr; refine ⟨t _ _ l r ?_,decide_eq_true ne⟩
  by_cases h : i.1=j.1
  · right
    by_cases e : i.1=B
    · exact e
    have a (k : Part) : (if d then right k else left k) → k ≠ B → size m k=1 := by
      cases d <;> cases k <;> simp [right,left,size]
    have f := one i (a _ l e)
    have g := one j (by rw [←h]; exact a _ l e)
    rw [h] at f; exact (ne (f.trans g.symm)).elim
  exact .inl h

theorem endpoints (d : Bool) :
    side d (rep m x) ∧ side d (rep m q) ∧ side d (rep m (tag d)) := by
  cases d <;> simp [side,left,right,rep,tag]

theorem sub (S : Node m → Prop) (c : IsClique (graph 0) S)
    (l : S (rep m x)) (r : S (rep m q)) : ∃ d, ∀ i, S i → side d i := by
  have h (i) (t : S i) : i.1=x ∨ i.1=q ∨ i.1=O ∨ i.1=B ∨ i.1=w := by
    by_cases e : rep m x=i
    · subst i; exact .inl rfl
    by_cases g : rep m q=i
    · subst i; exact .inr (.inl rfl)
    have k (j : Part) : adj 0 x j = true → adj 0 q j = true →
        j=x ∨ j=q ∨ j=O ∨ j=B ∨ j=w := by cases j <;> decide +kernel
    exact k i.1 (Bool.and_eq_true_iff.mp (c _ l _ t e)).1 (Bool.and_eq_true_iff.mp (c _ r _ t g)).1
  by_cases p : S (rep m O)
  · refine ⟨true,fun i u => ?_⟩
    by_cases e : rep m O=i
    · subst i; exact .inr (.inr rfl)
    have j (k : Part) : adj 0 O k = true → k ≠ B ∧ k ≠ w := by cases k <;> decide +kernel
    have := j i.1 (Bool.and_eq_true_iff.mp (c _ p _ u e)).1
    have := h i u
    change right i.1; unfold right; grind
  refine ⟨false,fun i u => ?_⟩
  have t : i.1 ≠ O := by
    intro e
    have q' : i = rep m O := (one i (by rw [e]; rfl)).trans (by rw [e])
    exact p (q' ▸ u)
  have := h i u
  change left i.1; unfold left; grind

theorem maxSide (m : Nat) (d : Bool) : MaxOn (graph 0) (vertices m) (side d) := by
  refine ⟨cl _ _,fun _ _ => all _,?_⟩
  intro i _ p
  have c : IsClique (graph 0) (fun v => v=i ∨ side d v) := by
    rintro a (rfl|u) b (rfl|v) n
    · contradiction
    · exact p _ v n
    · exact (sym _ _ _).trans (p _ u (Ne.symm n))
    exact cl _ _ _ u _ v n
  obtain ⟨u,v,w'⟩ := endpoints (m:=m) d
  obtain ⟨e,h⟩ := sub _ c (.inr u) (.inr v)
  have g := h _ (.inr w')
  have eq : d=e := by cases d <;> cases e <;> simp [tag,side,rep,left,right] at g ⊢
  subst e; exact h _ (.inl rfl)

def extra (d a : Bool) : Part :=
  if d then (if a then R else P) else (if a then T else s)

theorem extend (d : Bool) (S : Node m → Prop) (h : MaxOn (graph 1) (vertices m) S)
    (p : ∀ i, S i → side d i) : False := by
  have k (b : Bool) (e : ¬S (rep m (if b then q else x))) : False := by
    let a := rep m (extra d b)
    have l (i : Part) : (if d then right i else left i) → i ≠ (if b then q else x) →
        adj 1 (extra d b) i = true := by
      cases d <;> cases b <;> cases i <;> unfold right left <;> decide +kernel
    have j := h.2.2 a (all _) (by
      intro v t n
      refine Bool.and_eq_true_iff.mpr ⟨l v.1 (p v t) ?_,decide_eq_true n⟩
      intro u
      have i : v=rep m (if b then q else x) :=
        (one v (by rw [u]; cases b <;> rfl)).trans (by rw [u])
      exact e (i ▸ t))
    have := p a j
    cases d <;> cases b <;> simp [a,side,extra,rep,left,right] at this
  have l : S (rep m x) := Classical.byContradiction (k false)
  have r : S (rep m q) := Classical.byContradiction (k true)
  exact Bool.false_ne_true ((edit m).2.1.symm.trans (h.1 _ l _ r (edit m).1))

theorem pair (m : Nat) :
    side (m:=m) true ≠ side false ∧
    (∀ S, MaxOn (graph 1) (vertices m) S → MaxOn (graph 0) (vertices m) S) ∧
    (∀ S, MaxOn (graph 0) (vertices m) S ∧ ¬MaxOn (graph 1) (vertices m) S ↔
      S=side true ∨ S=side false) := by
  have birth (S) (h : MaxOn (graph 0) (vertices m) S)
      (g : ¬MaxOn (graph 1) (vertices m) S) : ∃ d, S = side d := by
    have both : S (rep m x) ∧ S (rep m q) := by
      apply Classical.byContradiction; intro p; apply g
      refine ⟨?_,h.2.1,fun i t e => h.2.2 i t (fun j v n =>
        ((edit m).2.2 _ _).mpr (.inl (e j v n)))⟩
      intro i l j r n
      rcases ((edit m).2.2 _ _).mp (h.1 _ l _ r n) with o|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact o
      · exact (p ⟨l,r⟩).elim
      exact (p ⟨r,l⟩).elim
    obtain ⟨d,k⟩ := sub S h.1 both.1 both.2
    exact ⟨d,funext fun i => propext ⟨k i,fun v =>
      h.2.2 i (all _) (fun j u n => cl m d i v j (k j u) n)⟩⟩
  refine ⟨?_,?_,fun S => ⟨?_,?_⟩⟩
  · intro e
    have := congrFun e (rep m O)
    simp [side,rep,right,left] at this
  · intro S g
    obtain ⟨U,c,p,t⟩ := CliqueReadout.extendScan (sym 0) (vertices m) S
      (fun i a j b n => ((edit m).2.2 _ _).mpr (.inl (g.1 i a j b n)))
    have k : MaxOn (graph 0) (vertices m) U := ⟨c,fun _ _ => all _,t⟩
    by_cases h : MaxOn (graph 1) (vertices m) U
    · have eq : S=U := funext fun i => propext ⟨p i,fun v =>
        g.2.2 i (all _) (fun j u n => h.1 i v j (p j u) n)⟩
      exact eq.symm ▸ k
    obtain ⟨d,rfl⟩ := birth U k h
    exact (extend d S g p).elim
  · intro h; obtain ⟨d,rfl⟩ := birth S h.1 h.2; cases d <;> simp
  rintro (rfl|rfl) <;> exact ⟨maxSide _ _,fun g => extend _ _ g (fun _ u => u)⟩
#print axioms pair
end DoubleBirth
