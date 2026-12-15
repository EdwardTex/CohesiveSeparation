import DeltaFamily

/- Maximal bicliques include empty shores.  No finiteness assumption. -/
namespace BiLoss
open DeltaFamily
variable {A B : Type} {G : A → B → Prop} {x : A} {y : B}
  {L : SetOf A} {R : SetOf B}

def flip (G : A → B → Prop) (b : B) (a : A) := G a b
def rows (G : A → B → Prop) (R : SetOf B) : SetOf A := fun a => sub R (G a)
def closed (G : A → B → Prop) (L : SetOf A) (R : SetOf B) :=
  L = rows G R ∧ R = rows (flip G) L
def add (G : A → B → Prop) (x : A) (y : B) (a : A) (b : B) :=
  G a b ∨ (a = x ∧ b = y)
def safe (G : A → B → Prop) (x : A) (y : B) (R : SetOf B) :=
  ∀ i, sub R (G i) → i ≠ x → G i y
def side (G : A → B → Prop) (x : A) (y : B) (R : SetOf B) :=
  R = rows (flip G) (rows G R) ∧ sub R (G x) ∧ safe G x y R

theorem monoSafe {T : SetOf B} (h : safe G x y R) (s : sub R T) : safe G x y T :=
  fun i a => h i (comp s a)

theorem sideExists : (∃ T, side G x y T) ↔ safe G x y (G x) := by
  constructor
  · rintro ⟨_,_,s,h⟩
    exact monoSafe h s
  · intro h
    refine ⟨G x,antisym ?_ ?_,reflSub _,h⟩
    · exact fun b e i q => q b e
    · exact fun b e => e x (reflSub _)

theorem grow (cl : closed G L R) (missing : ¬G x y) :
    R ≠ rows (flip (add G x y)) L ↔ side G x y R := by
  have lr : ∀ a, L a ↔ sub R (G a) := by rw [cl.1]; exact fun _ => Iff.rfl
  have rl : ∀ b, R b ↔ sub L (flip G b) := by rw [cl.2]; exact fun _ => Iff.rfl
  constructor
  · intro n
    have w : ∃ b, rows (flip (add G x y)) L b ∧ ¬R b := by
      apply Classical.byContradiction
      intro h
      apply n
      exact antisym (fun b t a l => .inl ((rl b).mp t a l))
        (fun b t => Classical.byContradiction fun u => h ⟨b,t,u⟩)
    obtain ⟨b,t,u⟩ := w
    have z : ∃ a, L a ∧ ¬G a b := by
      apply Classical.byContradiction
      intro h
      exact u ((rl b).mpr (fun a l => Classical.byContradiction fun v => h ⟨a,l,v⟩))
    obtain ⟨a,l,v⟩ := z
    obtain ⟨rfl,rfl⟩ := (t a l).resolve_left v
    refine ⟨cl.2.trans (congrArg _ cl.1),(lr a).mp l,?_⟩
    exact fun i q d => (t i ((lr i).mpr q)).resolve_right fun h => d h.1
  · rintro ⟨_,s,h⟩ eq
    have t : R y := by
      apply show sub (rows (flip (add G x y)) L) R from eq ▸ reflSub _
      intro i l
      by_cases e : i = x
      · exact .inr ⟨e,rfl⟩
      · exact .inl (h _ ((lr i).mp l) e)
    exact missing (s _ t)

theorem loss (cl : closed G L R) (missing : ¬G x y) :
    ¬closed (add G x y) L R ↔ side G x y R ∨ side (flip G) y x L := by
  have eq : add (flip G) y x = flip (add G x y) := by
    funext a b
    simp only [add,flip,and_comm]
  have g := grow (G:=flip G) (x:=y) (y:=x) (L:=R) (R:=L) ⟨cl.2,cl.1⟩ missing
  rw [eq] at g
  rw [←grow cl missing, ←g]
  change ¬(_ ∧ _) ↔ _ ∨ L ≠ rows (add G x y) R
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr fun n l => h ⟨l,Classical.byContradiction n⟩,
    fun h c => h.elim (· c.2) (· c.1)⟩

theorem existsLoss (missing : ¬G x y) :
    (∃ L R, closed G L R ∧ ¬closed (add G x y) L R) ↔
      safe G x y (G x) ∨ safe (flip G) y x (flip G y) := by
  rw [←sideExists,←sideExists]
  constructor
  · rintro ⟨L,R,c,n⟩
    exact ((loss c missing).mp n).imp (fun h => ⟨R,h⟩) (fun h => ⟨L,h⟩)
  · rintro (⟨R,h⟩|⟨L,h⟩)
    · have c : closed G (rows G R) R := ⟨rfl,h.1⟩
      exact ⟨_,_,c,(loss c missing).mpr (.inl h)⟩
    · have c : closed G L (rows (flip G) L) := ⟨h.1,rfl⟩
      exact ⟨_,_,c,(loss c missing).mpr (.inr h)⟩

end BiLoss
