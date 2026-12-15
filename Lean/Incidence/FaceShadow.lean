import FaceBranch

/- Retain a p-record precisely when it is compatible with the entire
   anchor. The anchor may be larger than a record. -/
namespace FaceShadow
open DeltaFamily FaceCount FaceBranch Mass Cone
variable {V : Type} {D : List V} {P C : Family V} {A E X W : SetOf V}
  {p r s k : Nat}

def uniform (D : List V) (p : Nat) (P : Family V) :=
  ∀ X, P X ↔ ∀ Y, num D Y = p → sub Y X → P Y

def keep (D : List V) (p : Nat) (P : Family V) (A : SetOf V) : Family V :=
  fun X => ∀ Y, num D Y = p → sub Y X → P (union A Y)

theorem her (h : uniform D p P) : hereditary P :=
  fun X Y i f => (h X).mpr (fun T n j => (h Y).mp f T n (comp j i))

theorem retained : uniform D p (keep D p P A) := by
  intro X
  exact ⟨fun f _ _ j _ n i => f _ n (comp i j),fun f Y n j => f Y n j Y n (reflSub _)⟩

theorem subset (h : uniform D p P) (f : keep D p P A X) : P X :=
  (h X).mpr (fun _ n j => her h _ _ (fun _ g => .inr g) (f _ n j))

theorem unchanged (h : uniform D p P) (f : P X) (i : sub A X) :
    keep D p P A X :=
  fun _ _ j => her h _ _ (fun z e => e.elim (i z) (j z)) f

theorem close (d : Ground D) (h : uniform D p P) (n : p ≤ num D X) :
    keep D p P A X ↔ P (union A X) := by
  refine ⟨fun f => (h _).mpr ?_,fun g _ _ i =>
    her h _ _ (fun _ e => e.imp_right (i _)) g⟩
  intro Y u i
  let Z := fun z => Y z ∧ X z
  have a : num D Z ≤ p := u ▸ Mass.mono D (P:=Z) (Q:=Y) (fun _ _ b => b.1)
  obtain ⟨T,j,l,m⟩ := fill d (A:=Z) (fun _ b => b.2) a n
  apply her h _ _ _ (f T m l)
  intro z b
  exact (i z b).imp_right fun e => j z ⟨b,e⟩

theorem forces (d : Ground D) (h : uniform D p P) (n : p ≤ num D X)
    (m : maximal (keep D p P A) X) : sub A X := by
  have t := unchanged h ((close d h n).mp m.1) (A:=A) (fun _ e => .inl e)
  exact fun _ e => m.2 _ t (fun _ q => .inr q) _ (.inl e)

theorem allTop (d : Ground D) (h : uniform D p P) (cap : top P D s) (ps : p ≤ s)
    (f : keep D p P A W) (n : num D W = s) : sub A W := by
  have g := (close d h (n.symm ▸ ps)).mp f
  exact fun _ e => (cap W (subset h f) n).2 _ g (fun _ t => .inr t) _ (.inl e)

/-- In particular, anchoring at E preserves all births, even short ones.
    Anchoring at E plus a varying point cuts out exactly its star. -/
theorem births (d : Ground D) (h : uniform D p P) (e : num D E = p) :
    birth (keep D p P A) E W ↔ birth P E W ∧ sub A W := by
  rw [birthIff,birthIff]
  constructor
  · rintro ⟨m,i⟩
    have n : p ≤ num D W := e ▸ Mass.mono D (fun _ _ => i _)
    have j := forces d h n m
    exact ⟨⟨⟨subset h m.1,fun _ t u => m.2 _ (unchanged h t (comp j u)) u⟩,i⟩,j⟩
  rintro ⟨⟨m,i⟩,j⟩
  exact ⟨⟨unchanged h m.1 j,fun _ g => m.2 _ (subset h g)⟩,i⟩

def feasible (D : List V) (E : SetOf V) (r s k : Nat) (P : Family V) :=
  ∃ C : Family V, (∃ W, C W) ∧ (∀ W, C W → sub E W ∧ P W ∧ num D W = s) ∧
    relative D E r k C

theorem preserve (h : uniform D p P) (f : feasible D E r s k P) :
    feasible D E r s k (keep D p P E) := by
  obtain ⟨C,a,b,c⟩ := f
  exact ⟨C,a,fun W u => ⟨(b W u).1,unchanged h (b W u).2.1 (b W u).1,(b W u).2.2⟩,c⟩

/-- A minimum over a class closed under record deletion has this property.
    We need only inclusion minimality of the birth family. -/
def minimal (D : List V) (p : Nat) (E : SetOf V) (r s k : Nat) (P : Family V) :=
  ∀ Q, uniform D p Q → (∀ W, Q W → P W) → feasible D E r s k Q →
    (∀ W, birth Q E W → birth P E W) → ∀ W, birth P E W → birth Q E W

theorem fails (d : Ground D) (h : uniform D p P) (e : num D E = p)
    (cap : top P D s) (opt : minimal D p E r s k P)
    (a : ∀ W, C W → sub E W ∧ P W ∧ num D W = s)
    {v : V} (left : ∃ W, C W ∧ W v) (right : ∃ W, C W ∧ ¬W v) :
    ¬relative D E r k (fun W => C W ∧ W v) := by
  intro g
  let Q := keep D p P (put E v)
  have b (W) : birth Q E W ↔ birth P E W ∧ sub (put E v) W := births d h e
  have f : feasible D E r s k Q := by
    refine ⟨fun W => C W ∧ W v,left,?_,g⟩
    rintro W ⟨t,u⟩
    obtain ⟨i,l,n⟩ := a W t
    exact ⟨i,unchanged h l (fun _ m => m.elim (i _) (fun w => w.symm ▸ u)),n⟩
  obtain ⟨W,t,u⟩ := right
  obtain ⟨i,l,n⟩ := a W t
  have j := opt Q retained (fun _ => subset h) f (fun _ z => ((b _).mp z).1) W
    (birthIff.mpr ⟨cap W l n,i⟩)
  exact u (((b W).mp j).2 v (.inr rfl))

theorem interface (d : Ground D) (h : uniform D p P) (e : num D E = p)
    (cap : top P D s) (opt : minimal D p E r s k P)
    (a : ∀ W, C W → sub E W ∧ P W ∧ num D W = s)
    (rel : relative D E r k C) (w : ∃ W, C W)
    (pr : p ≤ r) (rs : r ≤ s) (k2 : 2 ≤ k) {x : V} (u : E x) :
    ∃ T, num D T = r ∧ ¬sub E T ∧ sub (drop E x) T ∧ (∃ W, C W ∧ sub T W) ∧
      ¬Many k (fun W => C W ∧ sub T W) := by
  obtain ⟨W,m⟩ := w
  obtain ⟨i,_,n⟩ := a W m
  obtain ⟨X,b,c,t⟩ := fill d i (e.symm ▸ pr) (n.symm ▸ rs)
  obtain ⟨Y,Z,g,l,ne⟩ := HubTruss.pair (BlockTools.weaken k2 (rel _ m X b c t))
  have diff : ∃ v, Y v ∧ ¬Z v := by
    apply Classical.byContradiction
    intro o
    exact ne (same d (fun v j => Classical.byContradiction fun q => o ⟨v,j,q⟩)
      ((a Y g.1).2.2.trans (a Z l.1).2.2.symm))
  obtain ⟨v,f,j⟩ := diff
  exact port d u (fun _ z => (a _ z).1) rel (fails d h e cap opt a ⟨Y,g.1,f⟩ ⟨Z,l.1,j⟩)

end FaceShadow
