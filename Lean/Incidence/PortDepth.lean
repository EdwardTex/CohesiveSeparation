import PortMessages

namespace PortDepth
open DemandCycle PortMessages Cone
variable {V I : Type} [DecidableEq I] (G : Host V I)

-- A rank certificate is checked on allowed transitions, independently of
-- the number of vertices of each type.
def rankOK (r : I → Nat) :=
  ∀ u i v, G.edge u i v → 0 < G.need u i →
  ∀ j, 0 < residual (G.need v j) (G.rev i) j → r j < r i

def rounds : Nat → Rel V I
  | 0 => fun _ _ _ => True
  | n + 1 => test G (rounds n)

theorem mono {P Q : Rel V I} (h : ∀ x j y, P x j y → Q x j y)
    {u i v} (m : test G P u i v) : test G Q u i v := by
  intro j
  exact BlockTools.mono (fun w t => ⟨⟨t.1.1,h _ _ _ t.1.2⟩,t.2⟩) (m j)

theorem fold {u i v} (m : test G (msg G) u i v) : msg G u i v := by
  refine ⟨fun x j y => test G (msg G) x j y,?_,m⟩
  exact fun _ _ _ p => mono G (fun _ _ _ => expand G) p

theorem sound {u i v} (h : msg G u i v) (n : Nat) : rounds G n u i v := by
  induction n generalizing u i v with
  | zero => trivial
  | succ n ih => exact mono G (fun _ _ _ m => ih m) (expand G h)

theorem empty (P : V → Prop) : Many 0 P :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem exactAt {r : I → Nat} (ok : rankOK G r) {n : Nat} {u i v}
    (e : G.edge u i v) (p : 0 < G.need u i) (d : r i < n)
    (m : rounds G n u i v) : msg G u i v := by
  induction n generalizing u i v with
  | zero => omega
  | succ n ih =>
    apply fold G
    intro j
    by_cases z : 0 < residual (G.need v j) (G.rev i) j
    · have l := ok u i v e p j z
      have pos : 0 < G.need v j := by
        unfold PortMessages.residual at z
        split at z <;> omega
      apply BlockTools.mono _ (m j)
      exact fun _ q => ⟨⟨q.1.1,ih q.1.1 pos (by omega) q.1.2⟩,q.2⟩
    · rw [Nat.eq_zero_of_not_pos z]
      exact empty _

theorem bounded {r : I → Nat} (ok : rankOK G r) {n} (limit : ∀ i, r i < n) (u : V) :
    live G.toSystem u ↔ ∀ i, Many (G.need u i) (child G (rounds G n) u i) := by
  rw [reconstruct]
  constructor
  · intro p i
    exact BlockTools.mono (fun _ q => ⟨q.1,sound G q.2 n⟩) (p i)
  · intro p i
    by_cases z : 0 < G.need u i
    · exact BlockTools.mono
        (fun _ q => ⟨q.1,exactAt G ok q.1 z (limit i) q.2⟩) (p i)
    · rw [Nat.eq_zero_of_not_pos z]
      exact empty _

end PortDepth
