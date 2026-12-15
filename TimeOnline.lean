import TimePad
import TwoBirthOnline

namespace TimeWire.OnlineHost
open Online SilentCore Event Pad
variable {d : Nat}
abbrev ArcName (M : Matrix d) := {e : Site d × Site d // allOn M e.1 e.2}

def bit (x y : Site d) : Bool :=
  match x, y with
  | .input _, .row .. | .col .., .output _ | .row .., .col .. => true
  | _, _ => false

def circuit (M : Matrix d) : Wiring (Site d) (ArcName M) where
  tail a := a.val.1
  head a := a.val.2
  outBit a := bit a.val.1 a.val.2
  inBit a := bit a.val.1 a.val.2
  outPin := by
    rintro ⟨⟨x,y⟩,p⟩ ⟨⟨z,w⟩,q⟩ e b
    change x = z at e
    subst z
    apply Subtype.ext
    simp only [Prod.mk.injEq,true_and]
    change bit x y = bit x w at b
    change allOn M x y at p
    change allOn M x w at q
    rcases p with p|⟨rfl,rfl⟩ <;> rcases q with q|⟨e,rfl⟩
    · cases p <;> cases q <;> simp_all [bit,Fin.ext_iff] <;> omega
    · exact (noOut _ (e ▸ p)).elim
    · exact (noOut _ q).elim
    · rfl
  inPin := by
    rintro ⟨⟨x,y⟩,p⟩ ⟨⟨z,w⟩,q⟩ e b
    change y = w at e
    subst w
    apply Subtype.ext
    simp only [Prod.mk.injEq,and_true]
    change bit x y = bit z y at b
    change allOn M x y at p
    change allOn M z y at q
    rcases p with p|⟨rfl,rfl⟩ <;> rcases q with q|⟨rfl,e⟩
    · cases p <;> cases q <;> simp_all [bit,Fin.ext_iff] <;> omega
    · exact (noIn _ (e ▸ p)).elim
    · exact (noIn _ q).elim
    · rfl

variable (M : Matrix d) (u v : Vec d)
def on (p : Nat) (a : ArcName M) := frame M u v p a.val.1 a.val.2
abbrev token (M : Matrix d) := Token (Place (Site d) (ArcName M)) (Event (Site d) (ArcName M))
def existsAt (p : Nat) : token M → Prop := active (Wiring.present (on M u v p))
abbrev sensor (M : Matrix d) : token M := .orig (.link (source d))
abbrev host (M : Matrix d) := pad (circuit M).net
def mem (p D k : Nat) (x : token M) := (host M).member (existsAt M u v p) D k x

theorem exactFrame (p : Nat) : (circuit M).graph (on M u v p) = frame M u v p := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,m,rfl,rfl⟩; exact m
  · exact fun m => ⟨⟨(x,y),inside _ _ _ _ _ _ m⟩,m,rfl,rfl⟩

theorem one (p : Nat) :
    existsAt M u v p = existsAt M u v (p+1) ∨
    ∃ a : ArcName M, let z : token M := .orig (.key a)
                     (host M).time z = 2 ∧ ¬existsAt M u v p z ∧
                     ∀ x, existsAt M u v (p+1) x ↔ existsAt M u v p x ∨ x = z := by
  rcases singleStep M u v p with e|⟨s,t,n,g⟩
  · left; unfold existsAt on; rw [e]
  · have w : frame M u v (p+1) t s := by rw [g]; exact .inr ⟨rfl,rfl⟩
    let a : ArcName M := ⟨(t,s),inside _ _ _ _ _ _ w⟩
    refine .inr ⟨a,rfl,n,?_⟩
    rintro ((_ | _ | _ | b | _ | _)|⟨x,l,r⟩) <;>
      simp [existsAt,active,Wiring.present,on,g,back,a,Subtype.ext_iff,Prod.ext_iff]

theorem off (p : Nat) (h : p ≤ slots d ∨ ¬yes M u v) :
    ∀ i, ¬Active ((circuit M).graph (on M u v p)) i := by
  rw [exactFrame,frame]
  split
  · exact acyclic order
  · rename_i late
    exact negative order bounded (fun e => h.resolve_left late (Online.query.mp e))

theorem profile (p : Nat) (h : p ≤ slots d ∨ ¬yes M u v)
    (x : token M) (a : existsAt M u v p x) (D k : Nat) :
    mem M u v p D k x ↔ k ≤ 1 ∨ (2 ≤ D ∧ k ≤ 2) :=
  Pad.silent _ _ (off M u v p h) _ a D k

theorem answer :
    mem M u v (slots d+1) 1 2 (sensor M) ↔ yes M u v := by
  unfold mem host existsAt sensor
  rw [lowScale (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)]
  have e : (circuit M).graph (on M u v (slots d+1)) = final M u v := by
    rw [exactFrame,frame,if_neg (Nat.not_succ_le_self _)]
  exact ((circuit M).query _ order bounded e).1.trans Online.query

def frozen (p : Nat) := ∀ x, existsAt M u v p x → existsAt M u v (p+1) x →
  ∀ D k, mem M u v p D k x ↔ mem M u v (p+1) D k x

theorem flag (p : Nat) (le : p ≤ slots d) :
    ¬frozen M u v p ↔ p = slots d ∧ yes M u v := by
  constructor
  · intro n
    apply Classical.byContradiction
    intro e
    have l : p+1 ≤ slots d ∨ ¬yes M u v := by
      rcases Nat.eq_or_lt_of_le le with r|r
      · exact .inr (fun y => e ⟨r,y⟩)
      · exact .inl r
    exact n (fun x a b D k => (profile _ _ _ _ (.inl le) _ a D k).trans
      (profile _ _ _ _ l _ b D k).symm)
  · rintro ⟨rfl,y⟩ f
    have z := (f (sensor M) trivial trivial 1 2).mpr ((answer M u v).mpr y)
    have := (profile M u v (slots d) (.inl le) (sensor M) trivial 1 2).mp z
    omega
end TimeWire.OnlineHost
