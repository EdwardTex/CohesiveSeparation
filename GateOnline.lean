import GateFamily

namespace GateFamily
open Online SilentCore TimeWire.OnlineHost TilePeel
variable {d p : Nat} {M : Matrix d} {u v : Vec d} {E F : Type}
    {I : F → E → Prop} {owner : F → TimeTiles.Node M} {on : F → Prop}


structure Host (M : Matrix d) (I : F → E → Prop) (owner : F → TimeTiles.Node M)
    (on : F → Prop) (u v : Vec d) (p : Nat) : Prop where
  wiring : Layout I owner Eq (TimeTiles.step M)
  awake : ∀ i, ready owner on i ↔ TimeTiles.enabled M u v p i

theorem down (h : Host M I owner on u v p) {U : TimeTiles.Node M → Prop}
    (l : stable Eq (TimeTiles.step M) (ready owner on) U) :
    Runs (frame M u v p) (fun i => U (.inl i)) := by
  intro i m
  obtain ⟨a,r,s⟩ := (l _ m).2 _ rfl
  cases a with
  | inl => exact False.elim s
  | inr a =>
    obtain ⟨j,q,t⟩ := (l _ r).2 _ rfl
    cases j with
    | inr => exact False.elim t
    | inl j =>
      change i = a.val.1 at s
      change j = a.val.2 at t
      exact ⟨j,q,by rw [s,t]; exact (h.awake _).mp (l _ r).1⟩

theorem up (h : Host M I owner on u v p) {U : Site d → Prop}
    (l : Runs (frame M u v p) U) :
    ∃ W, stable Eq (TimeTiles.step M) (ready owner on) W ∧ ∀ i, U i → W (.inl i) := by
  let W : TimeTiles.Node M → Prop
    | .inl i => U i
    | .inr a => TimeWire.OnlineHost.on M u v p a ∧ U a.val.2
  refine ⟨W,?_,fun _ t => t⟩
  rintro (i|a) m
  · obtain ⟨j,q,t⟩ := l _ m
    refine ⟨(h.awake _).mpr trivial,?_⟩
    rintro _ rfl
    exact ⟨.inr ⟨(i,j),inside _ _ _ _ _ _ t⟩,⟨t,q⟩,rfl⟩
  · refine ⟨(h.awake _).mpr m.1,?_⟩
    rintro _ rfl
    exact ⟨.inl a.val.2,m.2,rfl⟩

theorem silent (h : Host M I owner on u v p)
    (a : p ≤ slots d ∨ ¬yes M u v) (e : E) : ¬live I on e := by
  apply quiet h.wiring
  rintro W g (i|b) m
  · exact TimeTiles.noCycle a (i:=i) ⟨_,m,down h g⟩
  · obtain ⟨j,l,u⟩ := (g _ m).2 _ rfl
    cases j with
    | inl j => exact TimeTiles.noCycle a (i:=j) ⟨_,l,down h g⟩
    | inr => exact False.elim u

theorem answer (h : Host M I owner on u v (slots d+1)) {e : E}
    (m : Mark I owner e (.inl (source d))) : live I on e ↔ yes M u v := by
  constructor
  · exact fun l => Classical.byContradiction (fun n => silent h (.inr n) _ l)
  · intro y
    obtain ⟨S,s,g⟩ := positive (Online.query.mpr y)
    have run : Runs (frame M u v (slots d+1)) S := by
      rw [frame,if_neg (Nat.not_succ_le_self _)]
      exact fun i a => (g i a).1
    obtain ⟨W,t,l⟩ := up h run
    exact (value h.wiring m).mpr ⟨W,l _ s,t⟩
end GateFamily
