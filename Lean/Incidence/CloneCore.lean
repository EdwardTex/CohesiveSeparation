import CloneCone

namespace CloneCore
open CloneCone Cone
variable {V : Type} {G H : V → V → Prop} {x y z : V} {k : Nat}

abbrev alive (G : V → V → Prop) (k : Nat) := core G k (fun _ => True)
def rich (G : V → V → Prop) (k : Nat) (x : V) := Many k (G x)

structure Update (H G : V → V → Prop) (x z : V) : Prop where
  sym : ∀ u v, G u v → G v u
  up : ∀ u v, H u v → G u v
  gain : ∀ u v, G u v → ¬ H u v → u=x ∨ (u=z ∧ v=x)


theorem degree (a : alive G k x) : rich G k x :=
  BlockTools.mono (fun _ p => p.1) (stable G k _ x a).2

theorem block (sym : ∀ u v, G u v → G v u)
    (m : Many k (fun y => G y = G x)) (d : rich G k x) (a : G x y ∨ G y = G x) :
    alive G k y := by
  refine ⟨fun v => G x v ∨ G v = G x,?_,a⟩
  rintro v (h|h)
  · exact ⟨trivial,BlockTools.mono (fun t e => ⟨sym _ _ (by rw [e]; exact h),.inr e⟩) m⟩
  refine ⟨trivial,BlockTools.mono (fun t e => ⟨?_,.inl e⟩) d⟩
  rw [h]
  exact e

theorem outside (u : Update H G x z) (f : alive G k x → alive H k x)
    (g : alive G k z → alive H k z) (a : alive G k y) : alive H k y := by
  refine ⟨fun v => alive G k v ∨ alive H k v,?_,.inl a⟩
  have old : ∀ v, alive H k v → Many k (fun w => H v w ∧ (alive G k w ∨ alive H k w)) :=
    fun v p => BlockTools.mono (fun _ q => ⟨q.1,.inr q.2⟩) (stable H k _ v p).2
  rintro v (p|p)
  · refine ⟨trivial,?_⟩
    by_cases b : v=x
    · subst v; exact old _ (f p)
    by_cases c : v=z
    · subst v; exact old _ (g p)
    refine BlockTools.mono ?_ (stable G k _ v p).2
    rintro w ⟨h,t⟩
    exact ⟨Classical.byContradiction (fun n => (u.gain _ _ h n).elim b (fun e => c e.1)),.inl t⟩
  exact ⟨trivial,old _ p⟩

theorem global (u : Update H G x z) (new : G x z)
    (m : Many k (fun y => G y = G x)) :
    (∃ v, alive G k v ∧ ¬alive H k v) ↔ rich G k x ∧ (¬alive H k x ∨ ¬alive H k z) := by
  constructor
  · rintro ⟨v,a,b⟩
    have t : alive G k x := by
      apply Classical.byContradiction
      intro n
      apply b
      refine ⟨alive G k,?_,a⟩
      intro w p
      refine ⟨trivial,BlockTools.mono ?_ (stable G k _ w p).2⟩
      rintro y ⟨h,q⟩
      by_cases old : H w y
      · exact ⟨old,q⟩
      exact ((u.gain w y h old).elim (fun e => n (e ▸ p)) (fun e => n (e.2 ▸ q))).elim
    refine ⟨degree t,?_⟩
    by_cases f : alive H k x
    · exact .inr (fun g => b (outside u (fun _ => f) (fun _ => g) a))
    exact .inl f
  rintro ⟨d,b|b⟩
  · exact ⟨x,block u.sym m d (.inr rfl),b⟩
  exact ⟨z,block u.sym m d (.inl new),b⟩

theorem raw (u : Update H G x z) (sym : ∀ a b, H a b → H b a) (new : G x z)
    (m : Many k (fun y => H y = G x ∧ G y = G x)) :
    (alive G k y ∧ ¬alive H k y) ↔ y=x ∧ rich G k x ∧ ¬rich H k x := by
  have a := BlockTools.mono (fun _ p => p.2) m
  have old : rich G k x → ∀ v, G x v → alive H k v := by
    intro d v h
    refine ⟨fun t => G x t ∨ H t = G x,?_,.inl h⟩
    rintro t (b|b)
    · exact ⟨trivial,BlockTools.mono (fun j e => ⟨sym _ _ (by rw [e.1]; exact b),.inr e.1⟩) m⟩
    refine ⟨trivial,BlockTools.mono (fun j e => ⟨?_,.inl e⟩) d⟩
    rw [b]
    exact e
  constructor
  · rintro ⟨p,n⟩
    have d := ((global u new a).mp ⟨_,p,n⟩).1
    have r := old d z new
    have c : ¬alive H k x := fun t => n (outside u (fun _ => t) (fun _ => r) p)
    have e : y=x := by
      apply Classical.byContradiction
      intro b
      apply n
      refine ⟨fun v => (alive G k v ∧ v ≠ x) ∨ alive H k v,?_,.inl ⟨p,b⟩⟩
      rintro v (⟨t,l⟩|t)
      · by_cases j : G x v
        · exact ⟨trivial,BlockTools.mono (fun _ q => ⟨q.1,.inr q.2⟩)
            (stable H k _ v (old d _ j)).2⟩
        refine ⟨trivial,BlockTools.mono ?_ (stable G k _ v t).2⟩
        rintro w ⟨h,s⟩
        have o : w ≠ x := fun b => j (b ▸ u.sym _ _ h)
        exact ⟨Classical.byContradiction (fun g => (u.gain _ _ h g).elim l (fun e => o e.2)),
          .inl ⟨s,o⟩⟩
      exact ⟨trivial,BlockTools.mono (fun _ q => ⟨q.1,.inr q.2⟩) (stable H k _ v t).2⟩
    exact ⟨e,d,fun h => c (extend trivial (BlockTools.mono
      (fun j t => ⟨t,old d j (u.up _ _ t)⟩) h))⟩
  rintro ⟨rfl,d,b⟩
  exact ⟨block u.sym a d (.inr rfl),fun h => b (degree h)⟩

end CloneCore
