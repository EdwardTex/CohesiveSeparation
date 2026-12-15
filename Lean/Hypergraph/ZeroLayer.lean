import UniformSeal

namespace ZeroLayer
open DeltaFamily UniformChange UniformSeal Cone BlockTools
variable {V : Type} {S E D : SetOf V} {r : Nat} {H : Family V}

/- Maximal r-faces are exactly the edges of simplex support zero. -/
theorem zero (s : size r S) :
    maximal (clique r H) S ↔ H S ∧ ¬level r H 1 S := by
  constructor
  · rintro ⟨c,m⟩
    refine ⟨c _ s (reflSub _),?_⟩
    rintro ⟨X,p,g⟩
    obtain ⟨f,t,_⟩ := (g _ p).2.2
    have h : clique r H (put S (f 0)) :=
      fun A a u => (g _ ((t 0).2 _ a u)).2.1
    exact (t 0).1 (m _ h (fun _ a => .inl a) _ (.inr rfl))
  · rintro ⟨h,n⟩
    refine ⟨fun A a u => (rigid a s u).symm ▸ h,?_⟩
    intro T c u z m
    apply Classical.byContradiction
    intro q
    have w : Many (1+r) T := inside s u ⟨fun _ => z,fun _ => ⟨m,q⟩,fun i j _ => Fin.ext (by omega)⟩
    exact n ⟨covered r 1 H,⟨s,T,c,u,w⟩,fun _ p => ⟨p.1,safe p⟩⟩

theorem crossing (s : size r S) (e : size r E) :
    loss (clique r H) E S ↔ before H E S ∧ ¬level r (before H E) 1 S ∧ level r H 1 S := by
  unfold loss
  rw [← pre e,zero s,zero s]
  unfold before
  grind

/- Conditions for preserving all other losses. A new vertex adjacent
   to at least r-1 base points of a clique can only see points from
   one old base edge. Shielding every old edge eliminates rank-r losses. -/
structure Clean (H : Family V) (r : Nat) (D E : SetOf V) : Prop extends Private H r D E where
  sealed : ∀ S, sub S D → size r S → before H E S → level r (before H E) 1 S
  contact : ∀ A, clique r H A → ¬sub A D → Many (r-1) (fun x => D x ∧ A x) →
    ∃ B, sub B D ∧ size r B ∧ before H E B ∧ ∀ x, D x → A x → B x

theorem exact (e : size r E) (p : Clean H r D E) :
    loss (clique r H) E S ↔ loss (ground H D r) E S ∧ ¬size r S := by
  constructor
  · intro a
    have original := ((losses (embed p.toPrivate) (groundHer _ _ _) (her _ _)).mp a).1
    refine ⟨original,fun s => ?_⟩
    have c := (crossing s e).mp a
    exact c.2.1 (p.sealed _ original.1.1.1.1 s c.1)
  · rintro ⟨m,n⟩
    apply (losses (embed p.toPrivate) (groundHer _ _ _) (her _ _)).mpr
    refine ⟨m,?_⟩
    intro A h u
    apply Classical.byContradiction
    intro v
    have a : sub S D := m.1.1.1.1
    have w : Many (r-1) S := by
      obtain ⟨_,T,x,t,y,q⟩ := (lossIff (groundHer H D r)).mp m
      have j := mono (birthIff.mp t).2 e.1
      rw [q]
      cases r with
      | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      | succ r => exact remove j x
    obtain ⟨B,b,g,l,d⟩ := p.contact A h.1 v (mono (fun _ q => ⟨a _ q,u _ q⟩) w)
    have z : clique r (before H E) B := fun T t f => (rigid t g f).symm ▸ l
    rw [pre e] at z
    have s : sub S B := fun x q => d x (a _ q) (u _ q)
    have j := m.1.2 B ⟨⟨b,z.1⟩,z.2⟩ s
    exact n ((antisym j s) ▸ g)
end ZeroLayer
