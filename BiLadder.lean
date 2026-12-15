import GateFamily

/- Logical incidence of two physical constructions. A cyclic strip of
   squares and a cyclic list of columns both force all cells of one gate.
   Extra private self-supported contacts can be omitted from incidence. -/
namespace BiLadder
open GateFamily SilentCore TilePeel Cone
variable {V G : Type} {n : V → Nat}
abbrev Cell (n : V → Nat) := (i : V) × Fin (n i + 2)
abbrev Obj (n : V → Nat) (G : Type) := Sum (Cell n × Cell n) G
def neighbors (f g : Cell n) :=
  f.1 = g.1 ∧ (f.2.val + 1 = g.2.val ∨ (f.2.val = n f.1 + 1 ∧ g.2.val = 0))
def ask (slot : G → Cell n) (i : V) (c : G) := (slot c).1 = i

structure Ports (slot : G → Cell n) (src : G → V → Prop) where
  send : G → Cell n → Prop
  different : ∀ c f, send c f → f ≠ slot c
  valid : ∀ c f, send c f → src c f.1
  copies : ∀ c i, src c i → Many 2 (fun f => send c f ∧ f.1 = i)

variable {slot : G → Cell n} {src : G → V → Prop} (p : Ports slot src)
def uses (p : Ports slot src) (f : Cell n) : Obj n G → Prop
  | .inl (a,b) => neighbors a b ∧ (f = a ∨ f = b)
  | .inr c => f = slot c ∨ p.send c f

theorem along {f g : Cell n} (h : neighbors f g) :
    Tie (uses p) f g ∧ Tie (uses p) g f := by
  refine ⟨⟨.inl (f,g),⟨h,.inl rfl⟩,⟨h,.inr rfl⟩,fun _ z => z.2.resolve_left⟩,
          ⟨.inl (f,g),⟨h,.inr rfl⟩,⟨h,.inl rfl⟩,fun _ z => z.2.resolve_right⟩⟩

theorem line (i : V) (s t : Fin (n i+2)) :
    Path (Tie (uses p)) ⟨i,s⟩ ⟨i,t⟩ := by
  have back (a : Nat) (h : a < n i+2) :
      Path (Tie (uses p)) ⟨i,⟨a,h⟩⟩ ⟨i,0⟩ := by
    induction a with
    | zero => exact .refl
    | succ a ih =>
      have q := (along p (f:=⟨i,⟨a,by omega⟩⟩) (g:=⟨i,⟨a+1,h⟩⟩) ⟨rfl,.inl rfl⟩).2
      have join {U : Type} {R : Dig U} {x y z} (e : R x y) (t : Path R y z) : Path R x z := by
        induction t with
        | refl => exact .step .refl e
        | step _ m ih => exact .step ih m
      exact join q (ih _)
  obtain ⟨b,t⟩ := t
  induction b with
  | zero => exact back s s.isLt
  | succ b ih =>
    exact .step (ih (by omega)) (along p (f:=⟨i,⟨b,by omega⟩⟩) (g:=⟨i,⟨b+1,t⟩⟩) ⟨rfl,.inl rfl⟩).1

theorem layout : Layout (uses p) Sigma.fst (ask slot) src := by
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ e
    change i = j at e
    subst j
    exact line p i s t
  · intro i c a
    refine ⟨slot c,.inr c,a,.inl rfl,fun f h l => p.valid c f (Or.resolve_left h l)⟩
  · rintro f (⟨u,v⟩|c) h
    · change neighbors u v ∧ (f = u ∨ f = v) at h
      have ne : u ≠ v := by
        rintro rfl
        have q := h.1.2
        omega
      left
      rcases h with ⟨t,rfl|rfl⟩
      · exact ⟨_,⟨t,.inr rfl⟩,ne.symm,t.1.symm⟩
      · exact ⟨_,⟨t,.inl rfl⟩,ne,t.1⟩
    · change f = slot c ∨ p.send c f at h
      rcases h with rfl|s
      · right
        refine ⟨c,rfl,?_⟩
        intro j e
        obtain ⟨g,⟨m,a⟩,_⟩ := TimeWire.Stream.other (slot c) (p.copies c j e)
        exact ⟨g,.inr m,p.different _ _ m,a⟩
      · obtain ⟨g,⟨m,a⟩,d⟩ := TimeWire.Stream.other f (p.copies c f.1 (p.valid _ _ s))
        exact .inl ⟨g,.inr m,d.symm,a⟩

def mark (n : V → Nat) (G : Type) (i : V) : Obj n G := .inl (⟨i,0⟩,⟨i,1⟩)

theorem probe (i : V) : Mark (uses p) Sigma.fst (mark n G i) i := by
  refine ⟨⟨⟨i,0⟩,⟨rfl,.inl rfl⟩,.inl rfl⟩,?_⟩
  intro f h
  rcases (show f = (⟨i,0⟩ : Cell n) ∨ f = ⟨i,1⟩ from h.2) with rfl|rfl <;> rfl

theorem read (on : Cell n → Prop) (i : V) :
    live (uses p) on (mark n G i) ↔ ∃ U, U i ∧ stable (ask slot) src (ready Sigma.fst on) U :=
  value (layout p) (probe p i)
end BiLadder
