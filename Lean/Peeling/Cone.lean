import Layers
import SilentCore

/- A physical triangle host. Degree and support use distinct witnesses. -/
namespace Cone
open SilentCore Layers
variable {V W : Type} {k : Nat}

def Many (k : Nat) (P : V → Prop) :=
  ∃ f : Fin k → V, (∀ i, P (f i)) ∧ ∀ i j, f i = f j → i = j

theorem mapMany {P : V → Prop} {Q : W → Prop} (R : V → W → Prop)
    (h : ∀ v, P v → ∃ w, Q w ∧ R v w)
    (inj : ∀ u v w, R u w → R v w → u = v) :
    Many k P → Many k Q := by
  rintro ⟨f,p,d⟩
  have ex := fun i => h (f i) (p i)
  let g := fun i => Classical.choose (ex i)
  have spec : ∀ i, Q (g i) ∧ R (f i) (g i) := fun i => Classical.choose_spec (ex i)
  refine ⟨g,fun i => (spec i).1,fun i j e => d _ _ (inj _ _ _ (spec i).2 ?_)⟩
  rw [e]
  exact (spec j).2

theorem three (P : V → Prop) : Many 3 P ↔ Three P := by
  constructor
  · rintro ⟨f,p,d⟩
    exact ⟨_,_,_,p 0,p 1,p 2,fun e => (by decide : (0:Fin 3) ≠ 1) (d _ _ e),
      fun e => (by decide : (0:Fin 3) ≠ 2) (d _ _ e),
      fun e => (by decide : (1:Fin 3) ≠ 2) (d _ _ e)⟩
  · rintro ⟨a,b,c,p,q,r,ab,ac,bc⟩
    let f := fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c
    refine ⟨f,fun i => ?_,fun i j => ?_⟩
    · unfold f; split <;> first | assumption | split <;> assumption
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> simp [f,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

def peel (G : Dig V) (k : Nat) (S : V → Prop) (x : V) :=
  S x ∧ Many k (fun y => S y ∧ G x y)
def tri (k : Nat) (D : Dig W) (x y : W) :=
  D x y ∧ Many k (fun z => D x z ∧ D y z)

abbrev Node (V : Type) (k : Nat) := Option (Sum V (Fin 3 × Fin k))
abbrev v (k : Nat) (x : V) : Node V k := some (.inl x)
def host (k : Nat) (G : Dig V) (S : V → Prop) : Dig (Node V k)
  | none, some (.inl x) | some (.inl x), none => S x
  | none, _ | _, none => False
  | some (.inl x), some (.inl y) => G x y
  | some (.inr a), some (.inr b) => a.1 ≠ b.1
  | _, _ => True

variable {G : Dig V} {S : V → Prop}
theorem spoke (x : V) :
    Many k (fun z => host k G S none z ∧ host k G S (v k x) z) ↔
    Many k (fun y => S y ∧ G x y) := by
  constructor
  · apply mapMany (fun z y => z = v k y)
    · rintro (_|(_|_)) p
      · exact False.elim p.1
      · exact ⟨_,p,rfl⟩
      · exact False.elim p.1
    · exact fun _ _ _ a b => a.trans b.symm
  · apply mapMany (fun y z => z = v k y)
    · exact fun y p => ⟨v k y,p,rfl⟩
    · intro a b z e f; simpa [v] using e.symm.trans f

def color : Sum V (Fin 3 × Fin k) → Fin 3
  | .inl _ => 0
  | .inr a => a.1

theorem permanent (a b : Sum V (Fin 3 × Fin k)) :
    Many k (fun z => host k G S (some a) z ∧ host k G S (some b) z) := by
  have aux : ∀ i j : Fin 3, ∃ c : Fin 3, i ≠ c ∧ j ≠ c := by
    intro i j
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,h⟩
    by_cases g : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,g⟩
    exact ⟨2,by omega⟩
  obtain ⟨c,p,q⟩ := aux (color a) (color b)
  refine ⟨fun i => some (.inr (c,i)),fun i => ⟨?_,?_⟩,by simp⟩
  · cases a <;> simp_all [host,color]
  · cases b <;> simp_all [host,color]

theorem step (G : Dig V) (k : Nat) (S : V → Prop) :
    tri k (host k G S) = host k G (peel G k S) := by
  funext a b
  rcases a with _|a <;> rcases b with _|b
  · simp [tri,host]
  · cases b with
    | inl x => exact propext (and_congr_right fun _ => spoke x)
    | inr => simp [tri,host]
  · cases a with
    | inl x =>
      have e : (fun z => host k G S (v k x) z ∧ host k G S none z) =
          (fun z => host k G S none z ∧ host k G S (v k x) z) := by funext z; exact propext and_comm
      unfold tri
      rw [show some (Sum.inl x) = v k x from rfl,e,spoke]
      rfl
    | inr => simp [tri,host]
  · exact propext ⟨fun h => by cases a <;> cases b <;> exact h.1,
      fun h => ⟨by cases a <;> cases b <;> exact h,permanent a b⟩⟩

theorem exact (G : Dig V) (k r : Nat) (S : V → Prop) :
    rounds (tri k) (host k G S) r = host k G (rounds (peel G k) S r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rounds,ih,step,rounds]

theorem edit (G H : Dig V) (k : Nat) (S : V → Prop) (a b : Node V k) :
    (¬ (host k G S a b ↔ host k H S a b)) ↔
    ∃ x y, a = v k x ∧ b = v k y ∧ ¬ (G x y ↔ H x y) := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> simp [host,v]

def coreAt (G : Dig V) (k : Nat) (x : V) :=
  ∃ S, S x ∧ ∀ y, S y → peel G k S y
def edgeAt (F : Dig W) (k : Nat) (a b : W) :=
  ∃ D, D a b ∧ (∀ x y, D x y → F x y) ∧ (∀ x y, D x y → tri k D x y)

theorem coreThree (G : Dig V) (x : V) : coreAt G 3 x ↔ Core G x := by
  simp only [coreAt,Core,peel,three]
  exact ⟨fun ⟨S,p,h⟩ => ⟨S,p,fun y q => (h y q).2⟩,
    fun ⟨S,p,h⟩ => ⟨S,p,fun y q => ⟨q,h y q⟩⟩⟩

theorem membership (G : Dig V) (k : Nat) (x : V) :
    edgeAt (host k G (fun _ => True)) k none (v k x) ↔ coreAt G k x := by
  constructor
  · rintro ⟨D,p,sub,h⟩
    refine ⟨fun y => D none (v k y),p,fun y q => ⟨q,?_⟩⟩
    apply (spoke (G:=G) (S:=fun z => D none (v k z)) y).mp
    obtain ⟨f,ok,inj⟩ := (h _ _ q).2
    refine ⟨f,fun i => ?_,inj⟩
    obtain ⟨a,b⟩ := ok i
    have u := sub _ _ a
    have w := sub _ _ b
    revert a u w
    generalize f i = z
    rintro a u w
    rcases z with _|(_|_)
    · exact False.elim u
    · exact ⟨a,w⟩
    · exact False.elim u
  · rintro ⟨S,p,h⟩
    refine ⟨host k G S,p,?_,?_⟩
    · rintro (_|(_|_)) (_|(_|_)) <;> simp [host]
    · rw [step]
      rintro (_|(_|_)) (_|(_|_)) <;> simp [host] <;> apply h

end Cone
