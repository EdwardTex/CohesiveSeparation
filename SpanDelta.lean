import DeltaFamily

/- A time coordinate is the start of a frequency window. A single edit
   can change many such coordinates, possibly in several disjoint runs. -/
namespace SpanDelta
open DeltaFamily
abbrev Span := SetOf Nat
abbrev Trace (V : Type) := SetOf V → Span
variable {V : Type} {P : Trace V} {G I J K : Span} {E S T : SetOf V}

def interval (I : Span) := (∃ t, I t) ∧
  ∀ i j, I i → I j → ∀ t, i ≤ t → t ≤ j → I t
def tall (A I : Span) := interval I ∧ sub I A ∧
  ∀ J, interval J → sub J A → sub I J → sub J I
def allAt (P : Trace V) (I : Span) : Family V := fun S => sub I (P S)
def her (P : Trace V) := ∀ A B, sub A B → sub (P B) (P A)
def top (P : Trace V) (S : SetOf V) (I : Span) :=
  maximal (allAt P I) S ∧ tall (P S) I
def pre (P : Trace V) (E : SetOf V) (G : Span) : Trace V :=
  fun S t => P S t ∧ ¬(sub E S ∧ G t)
def hit (G I : Span) := ∃ t, G t ∧ I t
def born (P : Trace V) (E : SetOf V) (G : Span) (S : SetOf V) (I : Span) :=
  top P S I ∧ ¬top (pre P E G) S I
def lost (P : Trace V) (E : SetOf V) (G : Span) (S : SetOf V) (I : Span) :=
  top (pre P E G) S I ∧ ¬top P S I

theorem merge (i : interval I) (j : interval J) (h : hit I J) :
    interval (union I J) := by
  obtain ⟨t,m,n⟩ := h
  refine ⟨⟨t,.inl m⟩,?_⟩
  rintro x y (a|a) (b|b) z l r
  · exact .inl (i.2 _ _ a b _ l r)
  · rcases Nat.le_total z t with q|q
    · exact .inl (i.2 _ _ a m _ l q)
    · exact .inr (j.2 _ _ n b _ q r)
  · rcases Nat.le_total z t with q|q
    · exact .inr (j.2 _ _ a n _ l q)
    · exact .inl (i.2 _ _ m b _ q r)
  · exact .inr (j.2 _ _ a b _ l r)

def stretch (A I : Span) : Span := fun t => ∃ J, interval J ∧ sub I J ∧ sub J A ∧ J t
theorem grow {A : Span} (i : interval I) (s : sub I A) :
    sub I (stretch A I) ∧ tall A (stretch A I) := by
  have v : sub I (stretch A I) := fun _ h => ⟨I,i,reflSub _,s,h⟩
  obtain ⟨x,m⟩ := i.1
  refine ⟨v,⟨⟨x,v x m⟩,?_⟩,fun _ ⟨_,_,_,w,t⟩ => w _ t,?_⟩
  · rintro y z ⟨J,a,b,c,d⟩ ⟨K,e,f,g,h⟩ t l r
    have p := merge a e ⟨x,b _ m,f _ m⟩
    exact ⟨_,p,fun _ q => .inl (b _ q),fun u q => q.elim (c u) (g u),
      p.2 _ _ (.inl d) (.inr h) t l r⟩
  · exact fun J a b c _ d => ⟨J,a,comp v c,b,d⟩

theorem only {A : Span} (a : tall A I) (b : tall A J) (h : hit I J) : I = J := by
  have u := merge a.1 b.1 h
  have v : sub (union I J) A := fun x q => q.elim (a.2.1 x) (b.2.1 x)
  exact antisym (fun x t => b.2.2 _ u v (fun _ m => .inr m) x (.inl t))
    (fun x t => a.2.2 _ u v (fun _ m => .inl m) x (.inr t))

theorem birth :
    born P E G S I ↔ top P S I ∧ sub E S ∧ hit G I := by
  constructor
  · rintro ⟨m,n⟩
    have w : ∃ t, I t ∧ sub E S ∧ G t := by
      apply Classical.byContradiction
      intro no
      have a : sub I (pre P E G S) :=
        fun x u => ⟨m.1.1 x u,fun q => no ⟨x,u,q⟩⟩
      exact n ⟨⟨a,fun T h => m.1.2 T (fun i b => (h i b).1)⟩,m.2.1,a,
        fun J j h => m.2.2.2 J j (fun x u => (h x u).1)⟩
    obtain ⟨t,i,e,g⟩ := w
    exact ⟨m,e,t,g,i⟩
  · rintro ⟨m,e,t,g,i⟩
    exact ⟨m,fun p => (p.1.1 t i).2 ⟨e,g⟩⟩

theorem widen (m : maximal (allAt P I) S) (d : interval I) :
    top P S (stretch (P S) I) := by
  obtain ⟨s,t⟩ := grow d m.1
  exact ⟨⟨t.2.1,fun T q => m.2 T (comp s q)⟩,t⟩

theorem vertexLoss (h : her P) (m : lost P E G S I) (a : ¬sub E S) :
    ∃ x, E x ∧ ¬S x ∧ born P E G (union S E) I ∧ S = drop (union S E) x := by
  have z := m.1
  have r : tall (P S) I := by
    have e : pre P E G S = P S := by funext t; simp [pre,a]
    exact e ▸ z.2
  have no : ¬maximal (allAt P I) S := fun q => m.2 ⟨q,r⟩
  have oldTop : maximal (old (allAt P I) E) S :=
    ⟨⟨r.2.1,a⟩,fun T q => z.1.2 T (fun t w => ⟨q.1 t w,fun u => q.2 u.1⟩)⟩
  obtain ⟨x,v,n,b,e⟩ := extension (P:=allAt P I)
    (fun A B u s => comp s (h A B u)) ⟨oldTop,no⟩
  have mx := (birthIff.mp b).1
  have g : hit G I := by
    apply Classical.byContradiction
    intro f
    exact no ⟨r.2.1,fun T q => z.1.2 T (fun t w => ⟨q t w,fun u => f ⟨t,u.2,w⟩⟩)⟩
  have t : tall (P (union S E)) I := ⟨r.1,mx.1,fun J l s =>
    r.2.2 J l (comp s (h _ _ (fun _ u => .inl u)))⟩
  exact ⟨x,v,n,birth.mpr ⟨⟨mx,t⟩,fun _ y => .inr y,g⟩,e⟩

theorem timeLoss (m : lost P E G S I) (a : sub E S) :
    born P E G S (stretch (P S) I) ∧ sub I (stretch (P S) I) ∧
    tall (fun x => stretch (P S) I x ∧ ¬G x) I := by
  have z := m.1
  have sub0 : sub I (P S) := fun x u => (z.1.1 _ u).1
  have safe : ∀ x, I x → ¬ G x := fun x u v => (z.1.1 _ u).2 ⟨a,v⟩
  have mx : maximal (allAt P I) S :=
    ⟨sub0,fun T q => z.1.2 T (fun x u => ⟨q x u,fun v => safe x u v.2⟩)⟩
  obtain ⟨u,t⟩ := grow z.2.1 sub0
  have g : hit G (stretch (P S) I) := by
    apply Classical.byContradiction
    intro no
    have eq := antisym u (z.2.2.2 _ t.1 (fun x b =>
      ⟨t.2.1 _ b,fun v => no ⟨x,v.2,b⟩⟩) u)
    exact m.2 ⟨mx,eq.symm ▸ t⟩
  exact ⟨birth.mpr ⟨⟨⟨t.2.1,fun T q => mx.2 T (comp u q)⟩,t⟩,a,g⟩,u,
    z.2.1,fun x w => ⟨u x w,safe x w⟩,fun J j b => z.2.2.2 J j
      (fun x y => ⟨t.2.1 x (b _ y).1,fun v => (b _ y).2 v.2⟩)⟩

def parent (E : SetOf V) (G : Span) (S : SetOf V) (I : Span)
    (T : SetOf V) (J : Span) :=
  (I = J ∧ ∃ x, E x ∧ S = drop T x) ∨
  (S = T ∧ tall (fun x => J x ∧ ¬G x) I)

theorem losses (h : her P) :
    lost P E G S I ↔ top (pre P E G) S I ∧
    ∃ T J, born P E G T J ∧ parent E G S I T J := by
  constructor
  · intro l
    refine ⟨l.1,?_⟩
    by_cases a : sub E S
    · obtain ⟨b,_,v⟩ := timeLoss l a
      exact ⟨_,_,b,.inr ⟨rfl,v⟩⟩
    · obtain ⟨x,y,_,b,e⟩ := vertexLoss h l a
      exact ⟨_,_,b,.inl ⟨rfl,x,y,e⟩⟩
  · rintro ⟨oldM,T,J,b,r⟩
    obtain ⟨z,c,t,g,i⟩ := birth.mp b
    refine ⟨oldM,fun m => ?_⟩
    rcases r with ⟨rfl,x,y,rfl⟩|⟨rfl,a⟩
    · exact (m.1.2 _ z.1.1 (fun _ u => u.1) x (c x y)).2 rfl
    · exact (a.2.1 t (m.2.2.2 J z.2.1 z.1.1 (fun x u => (a.2.1 x u).1) t i)).2 g

theorem unique {U : SetOf V} {L : Span} (b : born P E G T J) (c : born P E G U L)
    (m : parent E G S I T J) (n : parent E G S I U L) : T = U ∧ J = L := by
  obtain ⟨z,p,_⟩ := birth.mp b
  obtain ⟨q,r,_⟩ := birth.mp c
  rcases m with ⟨rfl,x,v,rfl⟩|⟨rfl,a⟩ <;> rcases n with ⟨d,y,w,k⟩|⟨d,l⟩
  · subst L
    have sub1 : sub T U := by
      intro i f
      by_cases e : i = x
      · exact e.symm ▸ r _ v
      · exact (k ▸ (show drop T x i from ⟨f,e⟩) : drop U y i).1
    exact ⟨antisym sub1 (z.1.2 _ q.1.1 sub1),rfl⟩
  · exact ((d.symm ▸ r : sub E (drop T x)) x v).2 rfl |>.elim
  · exact (((k ▸ p : sub E (drop U y)) y w).2 rfl).elim
  · subst U
    obtain ⟨i,m⟩ := a.1.1
    exact ⟨rfl,only z.2 q.2 ⟨i,(a.2.1 _ m).1,(l.2.1 _ m).1⟩⟩
end SpanDelta
