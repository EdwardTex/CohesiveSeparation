import CloneCone
import OnlineDAG

/- A matrix entry has k by k cross edges. Third points are indexed by
   Fin k. Exactly one is shared, the other k-1 are private to the entry.
   P stores cross edges, L,R incidences with private points. At the
   shared point only availability is needed for the upper bound. -/
namespace TwinProduct
open Cone Online
variable {d k : Nat} {M : Matrix d} {u v : Vec d}

def ready (u : Vec d) (i : Idx d) (a : Fin k) := a.val ≠ 0 ∨ u i

structure Slice (k : Nat) where
  P : Fin k → Fin k → Prop
  L : Fin k → Fin k → Prop
  R : Fin k → Fin k → Prop

def triangle (s : Slice k) (a b c : Fin k) := s.P a b ∧ s.L a c ∧ s.R b c

structure Valid (k : Nat) (m : Prop) (l r : Fin k → Prop) (s : Slice k) : Prop where
  cross : ∀ a b, s.P a b → m ∧ Many k (triangle s a b)
  left : ∀ a c, s.L a c → (c.val = 0 → l a) ∧
    (c.val ≠ 0 → Many k (fun b => triangle s a b c))
  right : ∀ b c, s.R b c → (c.val = 0 → r b) ∧
    (c.val ≠ 0 → Many k (fun a => triangle s a b c))

theorem force {s : Slice k} {m : Prop} {l r : Fin k → Prop}
    (h : Valid k m l r s) (p : 2 ≤ k) {a b} (z : s.P a b) :
    m ∧ (∀ i, l i) ∧ (∀ j, r j) := by
  let c : Fin k := ⟨1,by omega⟩
  let o : Fin k := ⟨0,by omega⟩
  have t := CloneCone.allUsed (h.cross _ _ z).2 c
  have left := (h.left _ _ t.2.1).2 (Nat.succ_ne_zero 0)
  have right := (h.right _ _ t.2.2).2 (Nat.succ_ne_zero 0)
  refine ⟨(h.cross _ _ z).1,fun i => ?_,fun j => ?_⟩
  · have g := CloneCone.allUsed (h.cross _ _ (CloneCone.allUsed right i).1).2 o
    exact (h.left _ _ g.2.1).1 rfl
  have g := CloneCone.allUsed (h.cross _ _ (CloneCone.allUsed left j).1).2 o
  exact (h.right _ _ g.2.2).1 rfl

def full (k : Nat) : Slice k := ⟨fun _ _ => True,fun _ _ => True,fun _ _ => True⟩

theorem realize {m : Prop} {l r : Fin k → Prop}
    (e : m) (a : ∀ i, l i) (b : ∀ j, r j) : Valid k m l r (full k) := by
  have t : ∀ i j c, triangle (full k) i j c := fun _ _ _ => ⟨trivial,trivial,trivial⟩
  exact ⟨fun _ _ _ => ⟨e,id,fun _ => t _ _ _,fun _ _ h => h⟩,
    fun i _ _ => ⟨fun _ => a i,fun _ => ⟨id,fun _ => t _ _ _,fun _ _ h => h⟩⟩,
    fun j _ _ => ⟨fun _ => b j,fun _ => ⟨id,fun _ => t _ _ _,fun _ _ h => h⟩⟩⟩

def hit (M : Matrix d) (u v : Vec d) (k : Nat) :=
  ∃ i j, ∃ s : Slice k, Valid k (M i j) (ready u i) (ready v j) s ∧ ∃ a b, s.P a b

theorem answer (p : 2 ≤ k) : hit M u v k ↔ yes M u v := by
  let o : Fin k := ⟨0,by omega⟩
  constructor
  · rintro ⟨i,j,s,h,a,b,q⟩
    obtain ⟨m,l,r⟩ := force h p q
    exact ⟨i,j,(l o).resolve_left (fun n => n rfl),m,(r o).resolve_left (fun n => n rfl)⟩
  rintro ⟨i,j,a,m,b⟩
  exact ⟨i,j,full k,realize m (fun _ => Or.inr a) (fun _ => Or.inr b),o,o,trivial⟩

theorem excessive {s : Slice k} (a b : Fin k) : ¬ Many (k+1) (triangle s a b) :=
  fun h => Nat.not_succ_le_self _ (BlockTools.finite _ h)

/-- The other k-1 indices always provide the lower level. -/
theorem reserve (k : Nat) : Many k (fun z : Fin (k+1) => z.val ≠ 0) :=
  ⟨Fin.succ,fun _ => Nat.succ_ne_zero _,fun _ _ e => Fin.succ_inj.mp e⟩

end TwinProduct
