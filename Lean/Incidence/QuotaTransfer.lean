import KeyedDeficit
import FaceBranch

/- A quota-preserving change of representation may merge keys.
   Count the loss and the available copies on opposite sides. -/
namespace QuotaTransfer
open DeltaFamily Keyed KeyedDeficit Cone
variable {K L : Type} {n m d c : Nat}

theorem copies (P : K → Prop) (pos : 0 < c) (h : Many n P) :
    Many (n*c) (fun z : K × Fin c => P z.1) := by
  obtain ⟨f,s,u⟩ := h
  let a (x : Fin (n*c)) : Fin n := ⟨x.val/c,(Nat.div_lt_iff_lt_mul pos).mpr x.isLt⟩
  let b (x : Fin (n*c)) : Fin c := ⟨x.val%c,Nat.mod_lt _ pos⟩
  refine ⟨fun x => (f (a x), b x),fun x => s _,fun x y e => ?_⟩
  have j : x.val / c = y.val / c := congrArg Fin.val (u _ _ (congrArg Prod.fst e))
  have k : x.val % c = y.val % c := congrArg Fin.val (congrArg Prod.snd e)
  exact Fin.ext (by rw [←Nat.mod_add_div x.val c,k,j,Nat.mod_add_div])

theorem listSize (l : List L) (d : Nat) :
    (l.flatMap fun y => (List.finRange d).map (fun i => (y,i))).length = l.length*d := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem cancel (P : L → Prop) (pos : 0 < d)
    (h : Many (m*d) (fun z : L × Fin d => P z.1)) : Many m P := by
  cases m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨l,sz,w⟩ := FaceBranch.shortlist bad
    have le := BlockTools.bound (xs:=l.flatMap fun y =>
      (List.finRange d).map (fun i => (y,i))) h
      (fun z a => List.mem_flatMap.mpr ⟨z.1,w _ a,List.mem_map.mpr ⟨z.2,List.mem_iff_getElem.mpr ⟨z.2.val,by simp,by simp⟩,rfl⟩⟩)
    rw [listSize] at le
    exact (Nat.not_lt_of_le le) (Nat.mul_lt_mul_of_pos_right (by omega) pos)

/-- A receipt records both the new key and the choice erased by projection. -/
structure Receipt (P : K → Prop) (Q : L → Prop) (n m : Nat) where
  clone : Nat
  loss : Nat
  positive : 0 < clone
  slots : 0 < loss
  budget : m*loss ≤ n*clone
  rel : (K × Fin clone) → (L × Fin loss) → Prop
  assign : ∀ x, P x.1 → ∃ y, Q y.1 ∧ rel x y
  unique : ∀ x y z, rel x z → rel y z → x = y

theorem pay {P : K → Prop} {Q : L → Prop} (r : Receipt P Q n m) (p : Many n P) :
    Many m Q :=
  cancel Q r.slots (BlockTools.weaken r.budget
    (mapMany r.rel r.assign r.unique (copies _ r.positive p)))

theorem weighted {a b z : Nat} (ord : d*a ≤ c*b) :
    (z*a)*d ≤ (z*b)*c := by
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm a d,Nat.mul_comm b c]
  exact Nat.mul_le_mul_left z ord

variable {A B I J W U : Type} {G : Graph A I K W} {H : Graph B J L U}
  {S : SetOf B}

/-- An individual candidate can choose a different parent and source
    request for each demand. All projected dependencies must be in S. -/
theorem project (ok : sub S H.obj)
    (transfer : ∀ x, S x → ∀ j, H.asks x j →
      ∃ y i, live G y ∧ G.asks y i ∧
        Nonempty (Receipt (credit G (live G) y i) (credit H S x j)
          (G.need y i) (H.need x j))) : sub S (live H) := by
  intro x a
  refine ⟨S,fun z l => ⟨ok _ l,fun j b => ?_⟩,a⟩
  obtain ⟨y,i,u,t,⟨r⟩⟩ := transfer z l j b
  exact pay r ((greatest y u).2 i t)

/-- Exact upper bound via an injection into the selected maximal faces. -/
theorem charge {P : K → Prop} {Q : L → Prop} (p : Many n P)
    (r : K → L → Prop) (send : ∀ k, P k → ∃ l, Q l ∧ r k l)
    (one : ∀ u v w, r u w → r v w → u = v) {rows : List L}
    (cover : ∀ l, Q l → l ∈ rows) : n ≤ rows.length :=
  BlockTools.bound (mapMany r send one p) cover

end QuotaTransfer
