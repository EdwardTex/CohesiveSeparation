import Keyed

/- Isolate one demand while exposing an entire two-parameter decomposition.
   T is the computational part. Q consists of permanent auxiliary objects. -/
namespace TwinSink
open Keyed DeltaFamily Cone
variable {A K W : Type} {G : Graph A Bool K W} {T Q : SetOf A} {a : A}

def pass (G : Graph A Bool K W) (S : SetOf A) (a : A) (i : Bool) :=
  Many (G.need a i) (fun k => ∃ w, G.rule a i k w ∧ sub (G.dep w) S)

def read (G : Graph A Bool K W) (T : SetOf A) (a : A) :=
  ∃ S, (∀ v, S v → T v ∧ pass G S v false) ∧ S a

structure Low (G : Graph A Bool K W) (T Q : SetOf A) : Prop where
  split : ∀ a, G.obj a ↔ T a ∨ Q a
  stable : sub Q (step G Q)
  ask : ∀ a, T a → G.asks a false
  flow : ∀ a, T a → pass G (fun v => Q v ∨ v=a) a true
  cycle : ∀ S a, T a → pass G S a false → pass G (fun v => T v ∧ S v) a false

theorem grow {S U : SetOf A} {i : Bool} (e : sub S U) (p : pass G S a i) :
    pass G U a i := BlockTools.mono
  (fun _ q => q.elim fun w t => ⟨w,t.1,comp t.2 e⟩) p

theorem low (h : Low G T Q) : live G a ↔ Q a ∨ read G T a := by
  constructor
  · intro p
    have l := greatest _ p
    rcases (h.split a).mp l.1 with b|b
    · refine .inr ⟨fun v => T v ∧ live G v,?_,b,p⟩
      exact fun v q => ⟨q.1,h.cycle _ _ q.1 ((greatest v q.2).2 false (h.ask _ q.1))⟩
    exact .inl b
  rintro (q|⟨S,s,p⟩)
  · exact ⟨_,h.stable,q⟩
  let U := union Q S
  refine ⟨U,?_,.inr p⟩
  rintro v (b|b)
  · exact mono G (fun _ t => .inl t) _ (h.stable _ b)
  obtain ⟨t,w⟩ := s v b
  refine ⟨(h.split v).mpr (.inl t),?_⟩
  intro i _
  cases i with
  | false => exact grow (U:=U) (fun _ q => .inr q) w
  | true => exact grow (S:=fun y => Q y ∨ y=v) (U:=U) (fun y q => q.elim Or.inl (fun e => Or.inr (show S y from e.symm ▸ b))) (h.flow _ t)

/-- For a quota outside the supported range, first remove the base
    objects B and then the spokes. Neither step assumes an acyclic graph. -/
structure High (G : Graph A Bool K W) (T Q B : SetOf A) : Prop where
  split : ∀ a, G.obj a → T a ∨ Q a
  first : ∀ a, B a → ¬step G G.obj a
  second : ∀ a, T a → ¬step G (fun v => G.obj v ∧ ¬B v) a

theorem high {B : SetOf A} (h : High G T Q B) :
    live G a ↔ ∃ S, sub S Q ∧ sub S (step G S) ∧ S a := by
  refine ⟨fun p => ⟨live G,?_,greatest,p⟩,fun ⟨S,_,s,p⟩ => ⟨S,s,p⟩⟩
  have obj : sub (live G) G.obj := fun _ q => (greatest _ q).1
  have after : sub (live G) (fun v => G.obj v ∧ ¬B v) :=
    fun v q => ⟨obj v q,fun b => h.first _ b (mono G obj _ (greatest _ q))⟩
  exact fun v q => (h.split v (obj v q)).resolve_left
    (fun t => h.second _ t (mono G after _ (greatest _ q)))

end TwinSink
