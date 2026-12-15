import BiLoss

/- Arbitrary simultaneous insertions and deletions of bipartite cells.
   Empty shores are allowed. -/
namespace BiBatch
open DeltaFamily BiLoss
variable {A B : Type} {P Q : A → B → Prop} {L : SetOf A} {R : SetOf B}
    {x : A} {y : B}

def compatible (P : A → B → Prop) (L : SetOf A) (R : SetOf B) :=
  ∀ a, L a → sub R (P a)

def lost (P Q : A → B → Prop) (L : SetOf A) (R : SetOf B) :=
  closed P L R ∧ ¬closed Q L R

def opens (P Q : A → B → Prop) (x : A) (y : B) (R : SetOf B) :=
  ¬P x y ∧ sub R (P x) ∧ sub (rows P R) (BiLoss.flip Q y)

def safe (P Q : A → B → Prop) (y : B) (R : SetOf B) :=
  sub (rows P R) (BiLoss.flip Q y)

theorem upward {T : SetOf B} (ok : safe P Q y R) (s : sub R T) : safe P Q y T :=
  fun i a => ok i (comp s a)

theorem root (P : A → B → Prop) (x : A) : closed P (rows P (P x)) (P x) := by
  refine ⟨rfl,antisym ?_ ?_⟩
  · exact fun b m i l => l b m
  exact fun b m => m x (reflSub _)

theorem extensionSound (h : closed P L R) (g : opens P Q x y R) : lost P Q L R := by
  refine ⟨h,fun c => ?_⟩
  have z : rows (BiLoss.flip Q) L y := by rw [h.1]; exact g.2.2
  exact g.1 (g.2.1 y (c.2.symm ▸ z))

theorem direct (h : closed P L R) (a : L x) (b : R y) (n : ¬Q x y) :
    lost P Q L R := by
  refine ⟨h,fun c => n ?_⟩
  have z : rows Q R x := c.1 ▸ a
  exact z _ b

theorem flipClosed : closed (BiLoss.flip P) R L ↔ closed P L R :=
  ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

theorem newColumn (cl : closed P L R) (ok : compatible Q L R)
    (n : R ≠ rows (BiLoss.flip Q) L) : ∃ a b, opens P Q a b R := by
  have w : ∃ b, rows (BiLoss.flip Q) L b ∧ ¬R b := by
    apply Classical.byContradiction
    intro t
    exact n (antisym (fun b e a l => ok a l b e)
      (fun b e => Classical.byContradiction fun m => t ⟨b,e,m⟩))
  obtain ⟨b,e,f⟩ := w
  have bad : ∃ a, L a ∧ ¬P a b := by
    apply Classical.byContradiction
    intro t
    apply f
    rw [cl.2]
    exact fun a l => Classical.byContradiction fun z => t ⟨a,l,z⟩
  obtain ⟨a,l,u⟩ := bad
  exact ⟨a,b,u,show rows P R a from cl.1 ▸ l,by rw [← cl.1]; exact e⟩

theorem classify (cl : closed P L R) :
    lost P Q L R ↔ (∃ a b, L a ∧ R b ∧ ¬Q a b) ∨
      (∃ a b, opens P Q a b R) ∨ ∃ b a, opens (BiLoss.flip P) (BiLoss.flip Q) b a L := by
  constructor
  · intro m
    by_cases d : ∃ a b, L a ∧ R b ∧ ¬Q a b
    · exact .inl d
    have ok : compatible Q L R :=
      fun a l b r => Classical.byContradiction fun q => d ⟨a,b,l,r,q⟩
    by_cases e : R = rows (BiLoss.flip Q) L
    · exact .inr (.inr (newColumn (flipClosed.mpr cl)
        (show compatible (BiLoss.flip Q) R L from fun b r a l => ok a l b r)
        (fun t => m.2 ⟨t,e⟩)))
    exact .inr (.inl (newColumn cl ok e))
  · rintro (⟨a,b,l,r,n⟩|⟨_,_,h⟩|⟨_,_,h⟩)
    · exact direct cl l r n
    · exact extensionSound cl h
    · exact ⟨cl,fun c => (extensionSound (flipClosed.mpr cl) h).2 (flipClosed.mpr c)⟩

def test (P Q : A → B → Prop) := ∃ a b, opens P Q a b (P a)

theorem lift (h : opens P Q x y R) : test P Q :=
  ⟨x,y,h.1,reflSub _,upward (P:=P) (Q:=Q) (y:=y) h.2.2 h.2.1⟩

theorem existsLoss :
    (∃ L R, lost P Q L R) ↔ (∃ a b, P a b ∧ ¬Q a b) ∨
      test P Q ∨ test (BiLoss.flip P) (BiLoss.flip Q) := by
  constructor
  · rintro ⟨L,R,h⟩
    rcases (classify h.1).mp h with ⟨a,b,l,r,n⟩|⟨_,_,g⟩|⟨_,_,g⟩
    · have u : rows P R a := h.1.1 ▸ l
      exact .inl ⟨a,b,u _ r,n⟩
    · exact .inr (.inl (lift g))
    · exact .inr (.inr (lift g))
  · rintro (⟨a,b,l,n⟩|⟨a,b,g⟩|⟨b,a,g⟩)
    · exact ⟨_,_,direct (root P a) (x:=a) (reflSub _) l n⟩
    · exact ⟨_,_,extensionSound (root P a) g⟩
    · have m := extensionSound (root (BiLoss.flip P) b) g
      exact ⟨_,_,flipClosed.mp m.1,fun h => m.2 (flipClosed.mpr h)⟩
end BiBatch
