import Incidence
import UniformChange

namespace Incidence
open Cone DeltaFamily
variable {V U A W : Type} {G : Graph A W} {H : Graph V U} {k b : Nat}

theorem strip {P : W → Prop} (L : List W) (p : Many (k+L.length) P) :
    Many k (fun w => P w ∧ w ∉ L) := by
  induction L generalizing P with
  | nil => simpa using p
  | cons a L ih =>
    rw [List.length_cons,←Nat.add_assoc] at p
    have u := ih (UniformChange.remove p a)
    exact BlockTools.mono (fun w q => ⟨q.1.1,fun e =>
      (List.mem_cons.mp e).elim q.1.2 q.2⟩) u

theorem attach {P : W → Prop} (L : List W) (nd : L.Nodup)
    (ok : ∀ w ∈ L, P w) (p : Many k (fun w => P w ∧ w ∉ L)) :
    Many (k+L.length) P := by
  induction L generalizing P with
  | nil => simpa using p
  | cons a L ih =>
    rw [List.length_cons,←Nat.add_assoc]
    obtain ⟨f,n⟩ := List.nodup_cons.mp nd
    have u : Many (k+L.length) (drop P a) := by
      apply ih n
      · exact fun w e => ⟨ok w (List.mem_cons_of_mem _ e),fun t => f (t ▸ e)⟩
      · apply BlockTools.mono _ p
        exact fun w q => ⟨⟨q.1,fun e => q.2 (List.mem_cons.mpr (.inl e))⟩,
          fun e => q.2 (List.mem_cons_of_mem _ e)⟩
    apply BlockTools.mono _ (BlockTools.addOne a u (fun v => v.2 rfl))
    rintro _ (rfl|q)
    · exact ok _ (by simp)
    · exact q.1

/- A source witness may connect a pair or give a single object
   a conditional unit of support. Padding is always present. -/
structure Ports (H : Graph V U) (G : Graph A W) (k b : Nat) where
  port : V → A
  base : V → List W
  wire : V → U → W
  size : ∀ x, (base x).length = b
  simple : ∀ x, (base x).Nodup
  onPort : ∀ x, G.obj (port x) ↔ H.obj x
  distinct : ∀ x u, H.wit u → H.edge x u → wire x u ∉ base x
  unique : ∀ x u v, H.wit u → H.wit v → H.edge x u → H.edge x v →
    wire x u = wire x v → u = v
  decode : ∀ x w, G.wit w → G.edge (port x) w → w ∉ base x →
    ∃ u, H.wit u ∧ H.edge x u ∧ w = wire x u ∧ ∀ y, H.edge y u → G.edge (port y) w
  padding : ∀ x w, w ∈ base x → G.wit w ∧ G.edge (port x) w ∧
    ∀ a, G.edge a w → a = port x ∨ live G (k+b) a
  encode : ∀ x u, H.wit u → H.edge x u → G.wit (wire x u) ∧ G.edge (port x) (wire x u) ∧
    ∀ a, G.edge a (wire x u) → live G (k+b) a ∨ ∃ y, H.edge y u ∧ a = port y

theorem transfer (p : Ports H G k b) (x : V) :
    live G (k+b) (p.port x) ↔ live H k x := by
  constructor
  · intro z
    refine ⟨fun y => live G (k+b) (p.port y),?_,z⟩
    intro y l
    refine ⟨(p.onPort y).mp (greatest _ l).1,?_⟩
    have m := (greatest _ l).2
    have n : Many (k+(p.base y).length) (usable G (live G (k+b)) (p.port y)) := by
      rw [p.size]; exact m
    apply mapMany (fun w u => w = p.wire y u) _ _ (strip _ n)
    · intro w v
      obtain ⟨u,e,j,t,f⟩ := p.decode y w v.1.1 v.1.2.1 v.2
      exact ⟨u,⟨e,j,fun a c => v.1.2.2 _ (f a c)⟩,t⟩
    · exact fun _ _ _ i j => i.trans j.symm
  · rintro ⟨S,d,h⟩
    let T := fun a => live G (k+b) a ∨ ∃ y, S y ∧ a = p.port y
    refine ⟨T,?_,.inr ⟨x,h,rfl⟩⟩
    rintro a (l|⟨y,e,rfl⟩)
    · refine ⟨(greatest _ l).1,BlockTools.mono ?_ (greatest _ l).2⟩
      exact fun _ v => ⟨v.1,v.2.1,fun _ t => .inl (v.2.2 _ t)⟩
    refine ⟨(p.onPort y).mpr (d y e).1,?_⟩
    conv => lhs; rw [←p.size y]
    apply attach _ (p.simple y)
    · intro w l
      obtain ⟨o,t,z⟩ := p.padding y w l
      exact ⟨o,t,fun a j => (z a j).elim (fun q => .inr ⟨y,e,q⟩) Or.inl⟩
    obtain ⟨f,u,i⟩ := (d y e).2
    refine ⟨fun j => p.wire y (f j),?_,fun j l t =>
      i j l (p.unique _ _ _ (u j).1 (u l).1 (u j).2.1 (u l).2.1 t)⟩
    intro j
    obtain ⟨o,t,q⟩ := p.encode _ _ (u j).1 (u j).2.1
    refine ⟨⟨o,t,?_⟩,p.distinct _ _ (u j).1 (u j).2.1⟩
    intro a z
    rcases q a z with l|⟨v,l,w⟩
    · exact .inl l
    · exact .inr ⟨v,(u j).2.2 _ l,w⟩
end Incidence
