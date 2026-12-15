import TriangleBlock

/- Profiles with strictly positive thresholds in all parts. -/
namespace Part
open SilentCore Cone BlockTools
variable {V C : Type} {col : V → C} {G D : Dig V} {t : C → Nat}

def Positive (t : C → Nat) := ∀ c, 0 < t c
def Proper (col : V → C) (G : Dig V) := ∀ x y, G x y → col x ≠ col y

def Good (col : V → C) (G : Dig V) (t : C → Nat) (S : V → Prop) :=
  ∀ x, S x → ∀ c, col x ≠ c → Many (t c) (fun y => S y ∧ G x y ∧ col y = c)
def core (col : V → C) (G : Dig V) (t : C → Nat) (x : V) :=
  ∃ S, S x ∧ Good col G t S

theorem greatest : Good col G t (core col G t) := by
  rintro x ⟨S,m,h⟩ c n
  exact mono (fun y p => ⟨⟨S,p.1,h⟩,p.2⟩) (h _ m c n)

def OK (col : V → C) (G D : Dig V) (t : C → Nat) :=
  TriangleBlock.Sym D ∧ (∀ x y, D x y → G x y) ∧
  ∀ x y, D x y → ∀ c, col x ≠ c → col y ≠ c →
    Many (t c) (fun z => D x z ∧ D y z ∧ col z = c)

def truss (col : V → C) (G : Dig V) (t : C → Nat) (x y : V) :=
  ∃ D, D x y ∧ OK col G D t

theorem get {k : Nat} {P : V → Prop} (p : 0 < k) (h : Many k P) :
    ∃ x, P x := by
  obtain ⟨f,m,_⟩ := h
  exact ⟨_,m ⟨0,p⟩⟩

theorem one {P : V → Prop} {v : V} (m : P v) : Many 1 P :=
  ⟨fun _ => v,fun _ => m,by intros; omega⟩

theorem next (pt : Positive t) (h : OK col G D t) {x y : V} (m : D x y)
    (c : C) (a : col x ≠ c) :
    ∃ z, D x z ∧ col z = c := by
  by_cases b : col y = c
  · exact ⟨_,m,b⟩
  obtain ⟨z,i,_,e⟩ := get (pt c) (h.2.2 _ _ m c a b)
  exact ⟨_,i,e⟩

def ThreeParts (C : Type) := ∀ i j : C, ∃ k, i ≠ k ∧ j ≠ k

theorem asCore (parts : ThreeParts C) (pt : Positive t) (h : OK col G D t) :
    Good col G t (fun x => ∃ y, D x y) := by
  rintro x ⟨y,m⟩ c a
  obtain ⟨d,i,j⟩ := parts (col x) c
  obtain ⟨w,u,e⟩ := next pt h m d i
  exact mono (fun z n => ⟨⟨x,h.1 _ _ n.1⟩,h.2.1 _ _ n.1,n.2.2⟩)
    (h.2.2 _ _ u c a (by rw [e]; exact Ne.symm j))

/- For three parts the other two edges of each fan need only the given
   triangle. A positive axis with off-axis entries one recovers raw support. -/
open scoped Classical
def ExactlyThree (C : Type) := ∀ i j k : C, i ≠ j → i ≠ k → j ≠ k →
  ∀ l, l = i ∨ l = j ∨ l = k
noncomputable def axis (c : C) (k : Nat) := fun d => if d = c then k else 1

theorem fan (three : ExactlyThree C) (s : TriangleBlock.Sym G)
    {x y : V} {c : C} (a : col x ≠ c) (b : col y ≠ c) (d : col x ≠ col y)
    (e : G x y) (k : Nat) :
    truss col G (axis c k) x y ↔ Many k (fun z => G x z ∧ G y z ∧ col z = c) := by
  constructor
  · rintro ⟨D,m,h⟩
    have v := h.2.2 x y m c a b
    simp only [axis,if_pos] at v
    exact mono (fun z p => ⟨h.2.1 _ _ p.1,h.2.1 _ _ p.2.1,p.2.2⟩) v
  · intro m
    let W := fun z => G x z ∧ G y z ∧ col z = c
    let D := fun i j => (i = x ∧ j = y) ∨ (i = y ∧ j = x) ∨
      ((i = x ∨ i = y) ∧ W j) ∨ ((j = x ∨ j = y) ∧ W i)
    have ds : TriangleBlock.Sym D := by unfold TriangleBlock.Sym D; grind
    have inc : ∀ i j, D i j → G i j := by
      rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl|rfl,h⟩|⟨rfl|rfl,h⟩)
      · exact e
      · exact s _ _ e
      · exact h.1
      · exact h.2.1
      · exact s _ _ h.1
      · exact s _ _ h.2.1
    refine ⟨D,.inl ⟨rfl,rfl⟩,ds,inc,?_⟩
    intro i j u l p q
    have cases3 := three _ _ _ d a b l
    have xy : D x y := .inl ⟨rfl,rfl⟩
    have xw : ∀ z, W z → D x z := fun z h => .inr (.inr (.inl ⟨.inl rfl,h⟩))
    have yw : ∀ z, W z → D y z := fun z h => .inr (.inr (.inl ⟨.inr rfl,h⟩))
    by_cases eq : l = c
    · subst l
      simp only [axis,if_pos]
      apply mono _ m
      intro z hz
      have xz := xw _ hz
      have yz := yw _ hz
      rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,w⟩|⟨_,w⟩
      · exact ⟨xz,yz,hz.2.2⟩
      · exact ⟨yz,xz,hz.2.2⟩
      · exact (q w.2.2).elim
      · exact (p w.2.2).elim
    · simp only [axis,if_neg eq]
      rcases cases3 with rfl|rfl|rfl
      · apply one (v:=x)
        unfold D at u
        grind [TriangleBlock.Sym]
      · apply one (v:=y)
        unfold D at u
        grind [TriangleBlock.Sym]
      · contradiction

theorem rigid (three : ExactlyThree C) (s : TriangleBlock.Sym G)
    {H : Dig V} (r : TriangleBlock.Sym H) (inc : ∀ i j, G i j → H i j)
    (L : List V) (all : ∀ i, i ∈ L) {x y z : V} (e : G x y)
    (a : col x ≠ col z) (b : col y ≠ col z) (d : col x ≠ col y)
    (same : ∀ t, Positive t → (truss col G t x y ↔ truss col H t x y))
    (xz : H x z) (yz : H y z) : G x z ∧ G y z := by
  let W := fun u => G x u ∧ G y u ∧ col u = col z
  apply Classical.byContradiction
  intro no
  have step : ∀ k, Many k W → Many (k+1) W := by
    intro k h
    have pos : Positive (axis (col z) (k+1)) := by
      intro c; unfold axis; split <;> omega
    apply (fan three s a b d e _).mp
    apply (same _ pos).mpr
    apply (fan three r a b d (inc _ _ e) _).mpr
    apply mono _ (addOne z h (fun m => no ⟨m.1,m.2.1⟩))
    rintro u (rfl|m)
    · exact ⟨xz,yz,rfl⟩
    · exact ⟨inc _ _ m.1,inc _ _ m.2.1,m.2.2⟩
  have unbounded : ∀ k, Many k W := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ k ih => exact step k ih
  exact Nat.not_succ_le_self _ (bound (unbounded (L.length+1)) (fun i _ => all i))
end Part
